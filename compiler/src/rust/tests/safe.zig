const std = @import("std");
const rust = @import("../mod.zig");
const t = std.testing;
const Edition = rust.ids.Edition;

const lang =
    \\ #[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\ impl Copy for i32 {} impl Copy for u8 {} impl Copy for usize {} impl Copy for bool {}
    \\ impl<T> [T] { #[lang="slice_len_fn"] fn len(&self) -> usize { 0 } }
;

/// The same with the receivers and parameters that `blaze-2027` writes.
const lang2027 =
    \\ #[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {} #[lang="drop_glue"] fn drop_glue<T>(mut _x: T) {}
    \\ impl Copy for i32 {} impl Copy for u8 {} impl Copy for u32 {} impl Copy for usize {} impl Copy for bool {}
    \\ impl<T> [T] { #[lang="slice_len_fn"] fn len(self) -> usize { 0 } }
;

const Input = struct {
    threadlocal var source: []const u8 = "";
    fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
        return source;
    }
};

/// The first fault of any function body, or null when all are accepted.
fn judge(a: std.mem.Allocator, src: []const u8, edition: Edition) !?[]const u8 {
    var kept: Kept = .{};
    return counted(a, src, edition, &kept);
}

/// What is left in the function bodies: the checks, and the operations that also compute whether they overflow.
const Kept = struct { checks: usize = 0, flags: usize = 0 };
fn counted(a: std.mem.Allocator, src: []const u8, edition: Edition, kept: *Kept) !?[]const u8 {
    Input.source = try std.mem.concat(a, u8, &.{ src, if (edition == .blaze2027) lang2027 else lang });
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const global = try a.create(rust.ty.Global);
    try global.init(a);
    const local = try a.create(rust.ty.Types.Local);
    try local.init(a);
    const ts: rust.ty.Types = .{ .global = global, .local = local };
    const tokens = try @import("../syntax/source.zig").lex(a, symbols, Input.source, edition);
    const tree = try rust.syntax.parseFull(a, &tokens);
    if (tree.tree.faults().len != 0) return tree.tree.faults()[0].message;
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "safe.rs", .read = Input.read, .edition = edition });
    if (names.faults().len != 0) return names.faults()[0].text;
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    for (0..names.rows.len) |i| @import("../items/check.zig").wellFormed(&q, .{ .crate = 0, .index = @intCast(i) }) catch {};
    if (q.faults.items.len != 0) return q.text(q.faults.items[0].reason);
    var cache: rust.flow.Cache = .{};
    for (0..names.rows.len) |i| {
        const d: rust.ids.Def = .{ .crate = 0, .index = @intCast(i) };
        const default = q.kind(d) == .anon_const and q.kind(q.parent(d).?) == .field;
        if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn and !default) continue;
        if (!default and q.node(d).item_fn.body == .none) continue;
        const h = try rust.body.lower(a, &names, d, symbols);
        const typed = try rust.body.check(a, ts, &q, &h);
        if (typed.faults.len != 0) return @tagName(typed.faults[0].code);
        if (default) continue;
        const sig = try q.signature(d);
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        const out = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &typed, try rust.types.fold.erase(ts, terms[terms.len - 1].term()), edition, false);
        if (out == .fault) return @tagName(out.fault.code);
        for (out.body.blocks) |block| {
            kept.checks += @intFromBool(block.terminator == .assert);
            for (out.body.statements[block.statements.start..][0..block.statements.len]) |s| {
                kept.flags += @intFromBool(s == .assign and s.assign.value == .checked);
            }
        }
    }
    return null;
}

const Case = struct { []const u8, ?[]const u8 };

fn each(edition: Edition, cases: []const Case) !void {
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const found = judge(arena.allocator(), case[0], edition) catch |err| {
            std.debug.print("{s}\n{s}\n", .{ case[0], @errorName(err) });
            return err;
        };
        const same = if (case[1]) |want| found != null and std.mem.startsWith(u8, found.?, want) else found == null;
        if (same) continue;
        std.debug.print("{s}\nwant {?s}\ngot {?s}\n", .{ case[0], case[1], found });
        return error.WrongVerdict;
    }
}

const callees =
    \\unsafe(bounds) fn at() -> i32 { 4 } unsafe(contract) fn plain() -> i32 { 4 }
    \\unsafe extern "C" { fn foreign() -> i32; static mut S: i32; } union U { a: i32, b: u8 }
;

test "rust.ext_safe a grant allows only the hazards it names" {
    const both = [_]Case{
        .{ callees ++ "fn f() -> i32 { unsafe(bounds) { at() } }", null },
        .{ callees ++ "fn f() -> i32 { unsafe(ffi) { foreign() } }", null },
        .{ callees ++ "fn f(p: *const i32) -> i32 { unsafe(bounds | ptr) { at(); *p } }", null },
        .{ callees ++ "fn f(p: *const i32) -> i32 { unsafe(bounds) { unsafe(ptr) { at(); *p } } }", null },
        .{ callees ++ "fn f(u: U) -> i32 { unsafe(union_field) { u.a } }", null },
        .{ callees ++ "fn f() -> i32 { unsafe(contract) { plain() } }", null },
        .{ callees ++ "fn f() -> i32 { at() }", "needs_unsafe" },
        .{ callees ++ "fn f() -> i32 { unsafe(ptr) { at() } }", "needs_unsafe" },
        .{ callees ++ "fn f() -> i32 { unsafe(bounds) { foreign() } }", "needs_unsafe" },
        .{ callees ++ "fn f() -> i32 { unsafe(ffi) { plain() } }", "needs_unsafe" },
        .{ callees ++ "fn f(p: *const i32) -> i32 { unsafe(bounds) { *p } }", "needs_unsafe" },
        .{ callees ++ "fn f(u: U) -> i32 { unsafe(ptr) { u.a } }", "needs_unsafe" },
        .{ "unsafe(ptr) fn f(p: *const i32) -> i32 { *p }", "needs_unsafe" },
        .{ "unsafe(ptr) fn f(p: *const i32) -> i32 { unsafe(ptr) { *p } }", null },
        .{ "fn f() { unsafe(speed) {} }", "unknown hazard" },
        .{ "fn f() { unsafe(ptr | ptr) {} }", "hazard named twice" },
        .{ "trait T { unsafe(ptr) fn m(&self); } impl T for u8 { unsafe(ptr) fn m(&self) {} }", null },
        .{ "trait T { unsafe(ptr | ffi) fn m(&self); } impl T for u8 { unsafe(ptr) fn m(&self) {} }", null },
        .{ "trait T { unsafe(ptr) fn m(&self); } impl T for u8 { unsafe(ffi) fn m(&self) {} }", "E0053" },
    };
    try each(.rust2024, &both);
    try each(.blaze, &both);
    const plain = "unsafe fn g(p: *const i32) -> i32 { *p }";
    try each(.rust2021, &.{ .{ plain, null }, .{ callees ++ "fn f() -> i32 { unsafe { at(); foreign(); plain() } }", null } });
    try each(.blaze, &.{ .{ plain, "name the hazard" }, .{ "fn f() { unsafe {} }", "name the hazard" } });
}

test "rust.ext_safe a match on a finite enum names every variant" {
    const e = "enum E { A, B(u8), C } ";
    const refused = [_][]const u8{
        e ++ "fn f(x: E) -> i32 { match x { E::A => 1, _ => 2 } }",
        e ++ "fn f(x: &E) -> i32 { match x { E::A => 1, _y => 2 } }",
        e ++ "fn f(x: &E, c: bool) -> i32 { match x { E::A => 1, _ if c => 3, E::B(_) | E::C => 2 } }",
    };
    for (refused) |src| {
        try each(.blaze, &.{.{ src, "wildcard_enum_arm" }});
        try each(.rust2024, &.{.{ src, null }});
    }
    try each(.blaze, &.{
        .{ e ++ "fn f(x: E) -> i32 { match x { E::A => 1, E::B(_) | E::C => 2 } }", null },
        .{ "fn f(x: i32) -> i32 { match x { 1 => 1, _ => 2 } }", null },
    });
}

test "rust.ext_safe measured counts use the current length" {
    const identity = "fn slot(xs: [u8], i: 0..xs.len()) -> 0..xs.len() { i } ";
    try each(.blaze2027, &.{
        .{ "fn f(xs: [u8], i: usize) -> u8 { xs[i] }", "index_may_be_outside" },
        .{ "fn f(xs: [u8], i: usize) -> u8 / {panic} { xs[i] }", null },
        .{ identity ++ "fn f(xs: [u8], i: usize) -> u8 / {} { if i < xs.len() { xs[slot(xs, i)] } else { 0 } }", null },
        .{ identity ++ "fn f(xs: [u8]) -> usize { slot(xs, 0) }", "index_may_be_outside" },
        .{ "fn f(xs: &[u8], i: 0..xs.len()) -> u8 / {} { xs[i] }", null },
        .{ "fn f(xs: &[u8], i: 0..xs.len()) -> 0..xs.len() { let j: 0..xs.len() = i; j }", null },
        .{ "fn f(xs: &[u8]) -> 0..xs.len() { 0 }", "index_may_be_outside" },
        .{ "fn f(xs: &[u8], i: usize) -> usize { let j: 0..xs.len() = i; j }", "index_may_be_outside" },
        .{ "fn f(xs: &[u8], i: usize) -> u8 / {} { if xs.len() > 0 { xs[i % xs.len()] } else { 0 } }", null },
    });
}

test "rust.ext_safe slots follow the direction of a length requirement" {
    const failed = "#[lang=\"panic\"] fn failed(_: &'static str) -> ! { loop {} } ";
    const body = "fn f(xs: [u8], ys: [u8], i: 0..xs.len()) -> u8 / {} { ys[i] }";
    try each(.blaze2027, &.{
        .{ failed ++ "#[blaze::requires(xs.len() == ys.len())] " ++ body, null },
        .{ failed ++ "#[blaze::requires(xs.len() <= ys.len())] " ++ body, null },
        .{ failed ++ "#[blaze::requires(ys.len() <= xs.len())] " ++ body, "index_may_be_outside" },
        .{ body, "index_may_be_outside" },
    });
}

test "rust.ext_safe replacement and alias writes change the current length" {
    const head = "fn f<'a>(xs: &'a [u8], ys: &'a [u8], i: 0..xs.len()) -> u8 / {} { let mut v = xs; ";
    try each(.blaze2027, &.{
        .{ head ++ "v = ys; v[i] }", "index_may_be_outside" },
        .{ head ++ "let p = &mut v; *p = ys; v[i] }", "index_may_be_outside" },
        .{ head ++ "if xs.len() <= ys.len() { v = ys; v[i] } else { 0 } }", null },
        .{ head ++ "if ys.len() < xs.len() { v = ys; v[i] } else { 0 } }", "index_may_be_outside" },
        .{ head ++ "v = ys; if i < v.len() { v[i] } else { 0 } }", null },
    });
}

test "rust.ext_safe arithmetic and indexing are proved or refused" {
    const accepted = [_][]const u8{
        "fn f(s: &[u8; 16], i: usize) -> u8 { s[(i & 15) ^ 9] }",
        "fn f(x: u8, y: u8) -> u8 { ((x & 63) ^ (y & 127)) + 128 }",
        "fn f(a: u8, b: u8) -> u8 { if a < 100 && b < 100 { a + b } else { 0 } }",
        "fn f(a: usize, b: usize) -> usize { if b <= a { a - b } else { b - a } }",
        "fn f(a: u32, b: u32) -> u32 { if b == 0 { return 0; } a / b + 0 }",
        "fn f(a: u32) -> u32 { (a & 7) * 9 + a % 10 }",
        "fn f(a: u32) -> u32 { a >> 3 }",
        "fn f(s: &[u8], i: usize) -> u8 { if i < s.len() { s[i] } else { 0 } }",
        "fn f(s: &[u8; 8], i: usize) -> u8 { s[i % 8] }",
        "fn f(s: &[u8]) -> usize { let mut i = 0; let mut n = 0; while i < s.len() { if s[i] == 0 { n = i; } i += 1; } n }",
        // Binary search: the midpoint neither overflows nor leaves the slice.
        "fn f(s: &[u8], x: u8) -> usize { let mut lo = 0; let mut hi = s.len(); while lo < hi { let mid = lo + (hi - lo) / 2; if s[mid] < x { lo = mid + 1; } else { hi = mid; } } lo }",
        "struct P { at: usize, end: usize } fn f(p: &mut P) -> usize { if p.at < p.end { p.at += 1; p.end - p.at } else { 0 } }",
    };
    const refused = [_]Case{
        .{ "fn f(a: u8, b: u8) -> u8 { a + b }", "arithmetic_may_overflow" },
        .{ "fn f(a: usize, b: usize) -> usize { a - b }", "arithmetic_may_overflow" },
        .{ "fn f(a: u8, b: u8) -> u8 { if a < 200 && b < 100 { a + b } else { 0 } }", "arithmetic_may_overflow" },
        .{ "fn f(a: i32) -> i32 { -a }", "arithmetic_may_overflow" },
        .{ "fn f(a: u32, b: u32) -> u32 { a << b }", "arithmetic_may_overflow" },
        .{ "fn f(a: u32, b: u32) -> u32 { a / b }", "divisor_may_be_zero" },
        .{ "fn f(a: i32, b: i32) -> i32 { if b != 0 { a / b } else { 0 } }", "arithmetic_may_overflow" },
        .{ "fn f(s: &[u8], i: usize) -> u8 { s[i] }", "index_may_be_outside" },
        .{ "fn f(s: &[u8; 15], i: usize) -> u8 { s[(i & 15) ^ 9] }", "index_may_be_outside" },
        .{ "fn f(s: &[u8], i: usize) -> u8 { if i <= s.len() { s[i] } else { 0 } }", "index_may_be_outside" },
        .{ "fn f(s: &[u8], mut i: usize) -> u8 { if i < s.len() { i += 1; s[i] } else { 0 } }", "index_may_be_outside" },
        .{ "fn f(s: &[u8]) -> u8 { let mut i = 0; let mut n = 0; while i < 10 { n = s[i]; i += 1; } n }", "index_may_be_outside" },
        .{ "fn f(n: u32) -> u8 { let mut i = 0; let mut k: u8 = 0; while i < n { k += 1; i += 1; } k }", "arithmetic_may_overflow" },
        .{ "struct P { at: usize, end: usize } fn f(p: &mut P) -> usize { if p.at < p.end { let q = &mut *p; q.end = 0; p.end - p.at } else { 0 } }", "arithmetic_may_overflow" },
        .{ "struct P { at: usize, end: usize } fn f(p: *mut P, q: &mut P) -> usize { if q.at < q.end { unsafe(ptr) { (*p).end = 0; } q.end - q.at } else { 0 } }", "arithmetic_may_overflow" },
        .{ "fn f(mut n: usize, s: &[u8]) -> u8 { if n < s.len() { let r = &mut n; *r = 100; s[n] } else { 0 } }", "index_may_be_outside" },
        // The check is older than the write through the pointer.
        .{ "fn g(_: &mut usize) {} fn f(s: &[u8], mut i: usize) -> u8 { if i < s.len() { g(&mut i); s[i] } else { 0 } }", "index_may_be_outside" },
        .{ "struct P { at: usize, end: usize } fn g(_: &mut P) {} fn f(p: &mut P) -> usize { if p.at < p.end { g(p); p.end - p.at } else { 0 } }", "arithmetic_may_overflow" },
    };
    for (accepted) |src| {
        try each(.blaze, &.{.{ src, null }});
        try each(.rust2024, &.{.{ src, null }});
    }
    for (refused) |case| {
        try each(.blaze, &.{.{ case[0], case[1] }});
        try each(.rust2024, &.{.{ case[0], null }});
    }
    // A function that says it may panic keeps the check.
    try each(.blaze, &.{
        .{ "fn f(s: &[u8], i: usize) -> u8 / {panic} { s[i] }", null },
        .{ "fn f(a: u32, b: u32) -> u32 / {panic} { a / b }", null },
        .{ "fn f(a: u32, b: u32) -> u32 / {panic} { a + b }", null },
        .{ "fn f(a: i32, b: i32) -> i32 / {panic} { a / b }", null },
    });
}

test "rust.ext_safe arithmetic that may overflow keeps its check unless the function promised not to panic" {
    const always = "arithmetic_always_overflows";
    const may = "arithmetic_may_overflow";
    // In `blaze-2027` a function without a row promises nothing.
    try each(.blaze2027, &.{
        .{ "fn f(a: i32) -> i32 { a + a }", null },
        .{ "fn f(n: u32) -> u8 { let mut i = 0; let mut k: u8 = 0; while i < n { k += 1; i += 1; } k }", null },
        .{ "fn f(a: i32, b: u32) -> i32 { ((-a * 3 - 1) << b) >> b }", null },
        .{ "fn f(a: i32) -> i32 / {} { a + a }", may },
        .{ "fn f(a: i32) -> i32 / {alloc} { let mut n = a; n -= 1; n }", may },
        .{ "#[blaze::nopanic] fn f(a: i32) -> i32 { -a }", may },
        .{ "fn f(a: u32, b: u32) -> u32 / {} { a << b }", may },
        .{ "fn f(a: u8, b: u8) -> u8 / {} { if a < 100 && b < 100 { a + b } else { 0 } }", null },
        .{ "fn f(n: usize) / {} { let mut i = 0; while i < n { i += 1; } }", null },
    });
    // No value fits, so a row makes no difference.
    const never = [_][]const u8{
        "fn f() -> u8 { 255 + 1 }",
        "fn f() -> i32 { let mut n = 2147483647; n += 1; n }",
        "fn f(a: usize, b: usize) -> usize { if a < b { a - b } else { 0 } }",
        "fn f(a: u8) -> u8 { if a > 200 { a * 2 } else { a } }",
        "fn f(a: i32) -> i32 { a << 32 }",
        "fn f(a: i32) -> i32 { if a == -2147483648 { -a } else { a } }",
    };
    for (never) |src| {
        for ([_]Edition{ .blaze, .blaze2027 }) |edition| try each(edition, &.{.{ src, always }});
        for ([_]Edition{ .rust2021, .rust2024 }) |edition| try each(edition, &.{.{ src, null }});
    }
    // A comparison that constants decide leaves code that never runs.
    try each(.blaze2027, &.{
        .{ "const N: usize = 0; fn f() -> usize { if N > 0 { N - 1 } else { 0 } }", null },
        .{ "const N: usize = 0; fn f() -> usize { if N == 0 { 0 } else { N - 1 } }", null },
    });
}

test "rust.ext_safe only what is not proved keeps a check" {
    const body = " { let mut sum = 0; for i in 0..a.len() { sum += a[i]; } sum }";
    const counts = [_]struct { []const u8, Edition, Kept }{
        // The parameter is guarded at entry. Neither use needs another check.
        .{ "fn f(xs: [u8], i: 0..xs.len()) -> u8 { let j: 0..xs.len() = i; xs[j] }", .blaze2027, .{ .checks = 1 } },
        // The sum has one; the counter and the index have none.
        .{ next2027 ++ "fn f(a: [u32]) -> u32" ++ body, .blaze2027, .{ .checks = 1, .flags = 1 } },
        .{ "fn f(a: [u32]) -> u32 { let mut sum = 0; let mut i = 0; while i < a.len() { sum += a[i]; i += 1; } sum }", .blaze2027, .{ .checks = 1, .flags = 1 } },
        .{ "fn f(n: usize) { let mut i = 0; while i < n { i += 1; } }", .blaze2027, .{} },
        .{ "fn f(a: u32, b: u32) -> u32 { a + b }", .blaze2027, .{ .checks = 1, .flags = 1 } },
        // Overflow checks are off in this build, which only Rust's editions follow.
        .{ next ++ "fn f(a: &[u32]) -> u32" ++ body, .rust2021, .{ .checks = 1 } },
        .{ "fn f(a: u32, b: u32) -> u32 { a + b }", .rust2021, .{} },
    };
    for (counts) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        errdefer std.debug.print("{s}\n", .{case[0]});
        var kept: Kept = .{};
        try t.expectEqual(null, try counted(arena.allocator(), case[0], case[1], &kept));
        try t.expectEqual(case[2], kept);
    }
}

test "rust.ext_safe short circuit guards constrain the values actually read" {
    const overflow = "arithmetic_may_overflow";
    try each(.blaze, &.{
        .{ "fn f(n: u32) -> u32 { if n == 0 || n > 24 { return 0; } (1u32 << n) - 1 }", null },
        .{ "fn f(n: u32) -> u32 { if n == 0 || n > 32 { return 0; } (1u32 << n) - 1 }", overflow },
        .{ "fn f(n: u32) -> u32 { if n == 0 || n >= 32 { return 0; } (2u32 << n) - 1 }", overflow },
        .{ "fn f(n: u32, b: bool) -> u32 { if n < 3 || n > 40 || b { return 0; } n - 3 }", null },
        .{ "fn f(n: u32, b: bool) -> u32 { if n >= 3 || b { n - 3 } else { 0 } }", overflow },
        .{ "fn f(a: usize, b: usize, c: usize) -> bool { if b <= a || b > c { return false; } b - a <= c - b }", null },
        .{ "fn f(a: usize, b: usize, c: usize) -> bool { if b <= a || c > b { return false; } b - a <= c - b }", overflow },
        .{ "fn f(s: &[u8], i: usize, b: bool) -> usize { if b || i >= s.len() { return 0; } i + 1 }", null },
        .{ "fn f(s: &[u8], i: usize, b: bool) -> usize { if b || i > s.len() { return 0; } i + 1 }", overflow },
        .{ "fn f(mut n: usize) { while n != 0 { n -= 1; } }", null },
        .{ "fn f(mut n: usize) { while n != 0 { n -= 2; } }", overflow },
        .{ "fn f(mut n: u8) -> u8 { if n == 0 || { n = 0; false } { return 0; } n - 1 }", "arithmetic_always_overflows" },
        .{ "fn f(mut n: u8) -> u8 { if n == 0 || n > 9 { return 0; } let p = &mut n; *p = 0; n - 1 }", overflow },
        .{ "fn clear(p: &mut u8) { *p = 0; } fn f(mut n: u8) -> u8 { if n == 0 || n > 9 { return 0; } clear(&mut n); n - 1 }", overflow },
    });
}

test "rust.ext_safe primitive conversions preserve bounds, unrelated calls do not" {
    const convert =
        \\trait Convert<T> { #[lang="from"] fn make(x: T) -> Self; }
        \\impl Convert<bool> for u8 { fn make(x: bool) -> u8 { if x { 1 } else { 0 } } }
        \\struct Flag(bool);
        \\impl Convert<Flag> for u8 { fn make(x: Flag) -> u8 { if x.0 { 255 } else { 0 } } }
    ;
    // The item says what a conversion returns, so its body here does not matter.
    const widen = convert ++
        \\impl Copy for u16 {} impl Copy for u64 {}
        \\impl Convert<u16> for u64 {
        \\    fn make(_: u16) -> u64 { 0 }
        \\}
    ;
    try each(.blaze, &.{
        .{ widen ++ "fn f(x: u16) -> u64 { u64::make(x) + 256 }", null },
        .{ widen ++ "fn f(x: u16) -> u64 { u64::make(x) + 18446744073709551615u64 }", "arithmetic_may_overflow" },
        .{ widen ++ "fn f(x: u16) -> u32 { if u64::make(x) > 31 { return 0; } 1u32 << x }", null },
        .{ widen ++ "fn f(x: u16) -> u32 { if u64::make(x) > 32 { return 0; } 1u32 << x }", "arithmetic_may_overflow" },
        .{ convert ++ "fn f(x: bool) -> u8 { u8::make(x) + 254 }", null },
        .{ convert ++ "fn f(x: bool) -> u8 { u8::make(x) + 255 }", "arithmetic_may_overflow" },
        .{ convert ++ "fn f(x: Flag) -> u8 { u8::make(x) + 1 }", "arithmetic_may_overflow" },
        .{ "fn make(_: u16) -> u64 { 18446744073709551615 } fn f(x: u16) -> u64 { make(x) + 256 }", "arithmetic_may_overflow" },
    });
}

/// `next` as `blaze-2027` writes it.
const next2027 =
    \\#[lang="Option"] type Option<T> { #[lang="None"] None | #[lang="Some"] Some(T) } use Option::*;
    \\#[lang="iterator"] trait Iterator { type Item; #[lang="next"] fn next(mut self) -> Option<Self::Item>; }
    \\trait IntoIterator { type I: Iterator; #[lang="into_iter"] fn into_iter(move self) -> Self::I; }
    \\impl<I: Iterator> IntoIterator for I { type I = I; fn into_iter(move self) -> I { self } }
    \\#[lang="Range"] type Range<T>(start: T, end: T)
    \\impl Iterator for Range<usize> { type Item = usize; fn next(mut self) -> Option<usize> { None } }
;

const next =
    \\#[lang="Option"] enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) } use Option::*;
    \\#[lang="iterator"] trait Iterator { type Item; #[lang="next"] fn next(&mut self) -> Option<Self::Item>; }
    \\trait IntoIterator { type I: Iterator; #[lang="into_iter"] fn into_iter(self) -> Self::I; }
    \\impl<I: Iterator> IntoIterator for I { type I = I; fn into_iter(self) -> I { self } }
    \\#[lang="Range"] struct Range<T> { start: T, end: T }
    \\impl Iterator for Range<usize> { type Item = usize; fn next(&mut self) -> Option<usize> { None } }
;

test "rust.ext_safe a loop over a range knows its bounds" {
    try each(.blaze, &.{
        .{ next ++ "fn f(s: &[u8]) -> u8 { let mut n = 0; for i in 0..s.len() { n = s[i]; } n }", null },
        .{ next ++ "fn f(s: &[u8], k: usize) -> u8 { let mut n = 0; for i in 0..k { n = s[i]; } n }", "index_may_be_outside" },
        .{ next ++ "fn f(s: &[u8]) -> usize { let mut n = 0; for i in 0..s.len() { n = s.len() - i; } n }", null },
    });
}

test "rust.ext_safe a function does not panic unasked" {
    const mono = rust.mono;
    const head = mono.bounds_fixture[0..std.mem.indexOf(u8, mono.bounds_fixture, "#[lang=\"panic_bounds_check\"]").?];
    const tail = mono.bounds_fixture[std.mem.indexOf(u8, mono.bounds_fixture, "// Reduced").?..];
    const panics = "#[lang=\"panic_bounds_check\"] fn failed(_: usize, _: usize) -> ! / {panic, io, diverge, unbounded} { loop {} } #[unsafe(no_mangle)] pub extern \"C\" ";
    const cases = [_]struct { []const u8, bool }{
        .{ "fn main() -> i32 / {panic, io, diverge, unbounded} { g(9) } fn g(i: usize) -> i32 / {panic, io, diverge, unbounded} { let a: [i32; 2] = [1i32, 2i32]; a[i] }", true },
        .{ "fn main() -> i32 { g(9) } fn g(i: usize) -> i32 / {panic, io, diverge, unbounded} { let a: [i32; 2] = [1i32, 2i32]; a[i] }", false },
        .{ "fn main() -> i32 { g(9) } fn g(i: usize) -> i32 { let a: [i32; 2] = [1i32, 2i32]; a[i % 2] }", true },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const result = rust.compile.singleEdition(a, try std.mem.concat(a, u8, &.{ head, panics, case[0], tail }), null, &out, .blaze);
        errdefer std.debug.print("{s}\n{s}\n", .{ case[0], out.fault orelse "" });
        if (case[1]) try result else {
            try t.expectError(error.EffectViolation, result);
            try t.expect(std.mem.indexOf(u8, out.fault.?, "panic") != null);
        }
    }
}

const stopping = @import("programs.zig").items ++
    \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {} impl Copy for i32 {} impl Copy for u8 {} impl Copy for u32 {} impl Copy for usize {}
    \\unsafe extern "C" { fn _exit(code: i32) -> !; }
    \\fn stop() -> ! { unsafe(ffi) { _exit(101) } }
    \\#[lang="panic_const_add_overflow"] fn add() -> ! { stop() } #[lang="panic_const_sub_overflow"] fn sub() -> ! { stop() }
    \\#[lang="panic_const_mul_overflow"] fn mul() -> ! { stop() } #[lang="panic_const_neg_overflow"] fn neg() -> ! { stop() }
    \\#[lang="panic_const_shl_overflow"] fn shl() -> ! { stop() } #[lang="panic_const_shr_overflow"] fn shr() -> ! { stop() }
    \\
;

/// What a program ends with after the release passes, in a process of its own. A check that failed ends it with 101.
fn ends(a: std.mem.Allocator, source: []const u8) !u8 {
    const fork = @import("../../codegen/executable_memory.zig").fork;
    var out: rust.mono.Product = .{};
    errdefer std.debug.print("{s}\n{s}\n", .{ source, out.fault orelse "" });
    const main = "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }";
    try rust.compile.singleEdition(a, try std.mem.concat(a, u8, &.{ stopping, source, main }), null, &out, .blaze2027);
    for (out.module.functions.items) |*f| _ = try @import("../../ir/opt/driver.zig").optimizeFunc(a, f);
    var code = try @import("../code/native_test.zig").publish(a, &out.module);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, out.entry);
    const pid = fork();
    if (pid < 0) return error.ForkFailed;
    if (pid == 0) std.c._exit(run());
    var status: c_int = 0;
    if (std.c.waitpid(pid, &status, 0) != pid or status & 0x7f != 0) return error.ProgramFailed;
    return @intCast(status >> 8 & 0xff);
}

test "rust.ext_safe an optimized program counts, and stops where a result does not fit" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const cases = [_]struct { []const u8, u8 }{
        .{ "fn count(n: u32) -> i32 { let mut k = 0; let mut i = 0; while i < n { k += 3; i += 1; } k } fn run() -> i32 { count(12) + 1 }", 37 },
        .{ "fn count(n: u32) -> u8 { let mut k: u8 = 250; let mut i = 0; while i < n { k += 1; i += 1; } k } fn run() -> i32 { count(6) as i32 }", 101 },
        .{ "fn count(n: u32) -> u8 { let mut k: u8 = 250; let mut i = 0; while i < n { k += 1; i += 1; } k } fn run() -> i32 { count(5) as i32 }", 255 },
        .{ "fn g(a: usize, b: usize) -> usize { a - b } fn run() -> i32 { g(3, 4); 0 }", 101 },
        .{ "fn g(a: i32) -> i32 { a * a } fn run() -> i32 { g(65536); 0 }", 101 },
        .{ "fn g(a: i32) -> i32 { -a } fn run() -> i32 { g(-2147483648); 0 }", 101 },
        .{ "fn g(a: i32, b: u32) -> i32 { a << b } fn run() -> i32 { g(1, 32); 0 }", 101 },
        .{ "fn g(a: i32, b: u32) -> i32 { a >> b } fn run() -> i32 { g(1, 32); 0 }", 101 },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try ends(arena.allocator(), case[0]));
    }
}

test "rust.ext_safe what the terms decide holds for every value" {
    const terms = @import("../flow/range/terms.zig");
    var random = std.Random.DefaultPrng.init(7);
    const r = random.random();
    const N = terms.N;
    const kinds = [_]terms.Kind{ .add, .sub, .mul, .div, .rem, .shr, .bit_and, .bit_or };
    const tests = [_]terms.Kind{ .lt, .le, .eq };
    var decided: u32 = 0;
    for (0..1500) |round| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var s: terms.Terms = .{ .a = arena.allocator() };
        const lo: i130 = if (round % 2 == 0) 0 else -4;
        const hi = lo + 7;
        var ids: [9]terms.Id = undefined;
        for (ids[0..3], 0..) |*id, i| id.* = try s.make(.{ .kind = .free, .a = @intCast(i), .lo = lo, .hi = hi });
        for (ids[3..5]) |*id| id.* = try s.int(r.intRangeAtMost(i8, @intCast(lo), @intCast(hi)));
        for (ids[5..], 5..) |*id, i| id.* = try s.op(kinds[r.uintLessThan(usize, kinds.len)], ids[r.uintLessThan(usize, i)], ids[r.uintLessThan(usize, i)], lo, hi);
        var conds: [4]terms.Id = undefined;
        for (&conds) |*c| c.* = try s.truth(tests[r.uintLessThan(usize, tests.len)], ids[r.uintLessThan(usize, 9)], ids[r.uintLessThan(usize, 9)]);
        const truths = [_]bool{ r.boolean(), r.boolean(), r.boolean() };
        var f: terms.Facts = .{};
        var possible = true;
        for (conds[0..3], truths) |c, v| {
            s.ask();
            possible = possible and try s.assume(&f, c, @intFromBool(v), true);
        }
        s.ask();
        const answer = s.decide(&f, conds[3]);
        if (answer != null) decided += 1;
        for (0..512) |n| {
            const at = [3]N{ lo + @as(N, @intCast(n % 8)), lo + @as(N, @intCast(n / 8 % 8)), lo + @as(N, @intCast(n / 64)) };
            // A value outside the type is a check that failed earlier.
            const real = for (ids) |id| {
                if (value(&s, id, at) == null) break false;
            } else true;
            if (!real) continue;
            const holds = for (conds[0..3], truths) |c, v| {
                if ((value(&s, c, at).? != 0) != v) break false;
            } else true;
            if (!holds) continue;
            try t.expect(possible);
            if (answer) |yes| try t.expectEqual(yes, value(&s, conds[3], at).? != 0);
        }
    }
    try t.expect(decided > 150);
}

fn value(s: *const @import("../flow/range/terms.zig").Terms, id: @import("../flow/range/terms.zig").Id, at: [3]i264) ?i264 {
    const x = s.get(id);
    if (x.kind == .int) return x.lo;
    if (x.kind == .free) return at[x.a];
    const a = value(s, @fromBackingInt(x.a), at) orelse return null;
    const b = value(s, @fromBackingInt(x.b), at) orelse return null;
    const v: i264 = switch (x.kind) {
        .add => a + b,
        .sub => a - b,
        .mul => a * b,
        .div => if (b == 0) return null else @divTrunc(a, b),
        .rem => if (b == 0) return null else @rem(a, b),
        .shr => if (b < 0) return null else a >> @intCast(b),
        .bit_and => a & b,
        .bit_or => a | b,
        .lt => @intFromBool(a < b),
        .le => @intFromBool(a <= b),
        .eq => @intFromBool(a == b),
        else => unreachable,
    };
    return if (v < x.lo or v > x.hi) null else v;
}

test "rust.ext_safe a path without its type takes the expected type" {
    const src =
        \\enum E { A, B(i32), C { x: i32 } } struct P { a: i32, b: i32 } struct W { e: E, p: P }
        \\impl E { fn made(x: i32) -> E { E::B(x) } fn other() -> i32 { 1 } const K: E = E::A; }
        \\impl P { const ZERO: P = P { a: 0, b: 0 }; } trait Tr { fn hid() -> Self; } impl Tr for E { fn hid() -> E { E::A } }
        \\#[lang="eq"] trait PartialEq<R = Self> { fn eq(&self, o: &R) -> bool; fn ne(&self, o: &R) -> bool; }
        \\impl PartialEq for E { fn eq(&self, o: &E) -> bool { true } fn ne(&self, o: &E) -> bool { true } }
        \\fn take(e: E, r: &E) {} struct G<T> { t: T } impl<T> G<T> { fn new(t: T) -> G<T> { G { t: t } } }
        \\
    ;
    const both = [_]Case{
        .{ src ++ "fn f() -> E { .A }", null },
        .{ src ++ "impl u8 { const TOP: u8 = 9; } fn f() -> u8 { .TOP }", null },
        .{ src ++ "fn f() -> E { .B(1) }", null },
        .{ src ++ "fn f() -> E { .C { x: 1 } }", null },
        .{ src ++ "fn f() -> P { .{ a: 1, b: 2 } }", null },
        .{ src ++ "fn f() -> W { .{ e: .B(3), p: .ZERO } }", null },
        .{ src ++ "fn f(c: bool) -> E { if c { .K } else { .made(2) } }", null },
        .{ src ++ "fn f() { take(.A, &.B(2)); let e: E = .A; }", null },
        .{ src ++ "fn f() -> G<i32> { .new(1) }", null },
        .{ src ++ "fn f(e: E) -> bool { e == .A }", null },
        .{ src ++ "fn f(e: &E) -> i32 { match e { .A => 0, .B(x) => *x, .C { x } => *x } }", null },
        .{ src ++ "fn f(p: P) -> i32 { let .{ a, .. } = p; a }", null },
        .{ src ++ "struct D { a: i32, b: i32 = 2 } fn f() -> D { .{ a: 1, .. } }", null },
        .{ src ++ "struct D<T> { a: T, b: i32 = 2 } fn f() -> D<u8> { D { a: 1, .. } }", null },
        .{ src ++ "struct D { a: i32, b: i32 = 2 } fn f() -> D { .{ b: 1, .. } }", "missing_field" },
        .{ src ++ "macro_rules! m { ($e:expr) => { E::A }; (.A) => { 1 } } fn f() -> i32 { m!(.A) }", null },
        .{ src ++ "fn f() { let e = .A; }", "write_the_type" },
        .{ src ++ "fn f() { .A.go(); }", "write_the_type" },
        .{ src ++ "struct D { a: i32 = true }", "mismatched_types" },
        .{ src ++ "fn f() -> E { .D }", "no_such_member" },
        .{ src ++ "fn f() -> E { .hid() }", "no_such_member" },
        .{ src ++ "fn f() -> E { .other() }", "mismatched_types" },
        .{ src ++ "fn f() -> E { .{ x: 1 } }", "no_such_member" },
        .{ src ++ "fn f() -> P { .{ a: 1 } }", "missing_field" },
        .{ src ++ "fn f<T>() -> T { .A }", "no_such_member" },
        .{ src ++ "fn f(e: E) { match e { .D => {} } }", "no_such_member" },
        .{ src ++ "fn f(p: P) { let .A = p; }", "no_such_member" },
    };
    try each(.rust2024, &both);
    const small = "enum E { A, B } ";
    try each(.rust2015, &.{
        .{ small ++ "fn f() { let e: E = .A; }", null },
        .{ small ++ "fn f() { let e: E = .D; }", "no_such_member" },
    });
    try each(.blaze, &both);
    const back = src ++ "fn f(c: bool) -> E { if c { return .A; } loop { break .B(1); } }";
    try each(.blaze, &.{.{ back, null }});
    try each(.rust2024, &.{.{ back, "" }});
}

/// Compiles `src` in the blaze edition and calls its `main`.
fn execute(a: std.mem.Allocator, src: []const u8) !i32 {
    const mono = rust.mono;
    const head = mono.fixture[0..std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    var out: mono.Product = .{};
    errdefer std.debug.print("{s}\n{s}\n", .{ src, out.fault orelse "" });
    try rust.compile.singleEdition(a, try std.mem.concat(a, u8, &.{ head, "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} impl Copy for i32 {}\n", src }), null, &out, .blaze);
    var image = try @import("../../codegen/aarch64.zig").compileModule(a, &out.module, .native, .native());
    defer image.deinit(a);
    var code = try @import("../../codegen/jit.zig").JitArena.loadNamed(a, &image, &out.module);
    defer code.deinit();
    return (try code.getFn(*const fn () callconv(.c) i32, out.entry))();
}

test "rust.ext_safe native code runs omitted types, default fields and plain data casts" {
    const host = @import("builtin");
    if (host.cpu.arch != .aarch64 or host.os.tag != .macos) return error.SkipZigTest;
    const cases = [_]struct { []const u8, i32 }{
        .{
            \\enum Mode { Off, Level(i32), Pair { x: i32, y: i32 } }
            \\const BASE: i32 = 64;
            \\struct Opts { mode: Mode, base: i32 = BASE, extra: i32 = 1 }
            \\impl Opts { fn new(n: i32) -> Opts { .{ mode: .Level(n), .. } } }
            \\fn score(o: Opts) -> i32 { (match o.mode { .Off => 0, .Level(n) => n, .Pair { x, y } => x | y }) | o.base | o.extra }
            \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
            \\    score(.new(16)) ^ score(.{ mode: .Pair { x: 2, y: 4 }, base: 0, extra: 8 }) ^ score(.{ mode: .Off, extra: 32, .. })
            \\}
            ,
            (16 | 64 | 1) ^ (2 | 4 | 8) ^ (64 | 32),
        },
        .{
            \\#[lang="plain_data"] trait Plain: Copy {} #[repr(C)] struct H { a: u16, b: [u8; 2] } impl Copy for H {} impl Plain for H {}
            \\fn cast<A: Plain, B: Plain>(a: A) -> B { let p = &a as *const A as *const B; unsafe(ptr) { *p } }
            \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { let h: H = cast(0x05040203i32); (h.a as i32) ^ (h.b[1] as i32) }
            ,
            0x0203 ^ 5,
        },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        try t.expectEqual(case[1], try execute(arena.allocator(), case[0]));
    }
}

test "rust.ext_safe the layout proves plain data and zero bytes" {
    const src =
        \\#[lang="plain_data"] trait Plain {} #[lang="zeroable"] trait Zero {} #[lang="phantom_data"] struct Ghost<T>;
        \\#[lang="unsafe_cell"] struct Cell<T> { v: T } fn plain<T: Plain>(t: T) {} fn zero<T: Zero>(t: T) {}
        \\
    ;
    const both = [_]Case{
        // Plain data: accepted.
        .{ src ++ "struct H { a: u32, b: [u16; 2] } impl Plain for H {} fn f(h: H) { plain(h) }", null },
        .{ src ++ "struct H { a: u8, b: u32, c: u16, d: u8 } impl Plain for H {}", null },
        .{ src ++ "#[repr(C, packed)] struct H { a: u8, b: u32 } impl Plain for H {}", null },
        .{ src ++ "const N: usize = 3; #[repr(C)] struct H { a: u8, b: [u8; N], c: i32 } impl Plain for H {}", null },
        .{ src ++ "struct H<T> { a: T, b: [T; 3], c: Ghost<T> } impl<T: Plain> Plain for H<T> {} fn f(h: H<f32>) { plain(h) }", null },
        .{ src ++ "union U { a: u32, b: f32 } impl Plain for U {}", null },
        .{ src ++ "fn f(a: [u8; 4], b: f64) { plain(a); plain(b); plain(3) }", null },
        // Refused, each at its own cause.
        .{ src ++ "#[repr(C)] struct H { a: u8, b: u32 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "#[repr(C)] struct H { a: u32, b: u16 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "#[repr(align(4))] struct H { a: u8 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "union U { a: u32, b: u8 } impl Plain for U {}", "padding_after_field" },
        .{ src ++ "#[repr(align(4))] struct P { a: u32, b: u8, c: u8, d: u16 } struct H { a: P, b: bool } impl Plain for P {} impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct Even { a: u8 } struct H { a: Even } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H { a: *const u8 } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H { a: (u8, u8) } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H<T> { a: T } impl<T> Plain for H<T> {}", "field_is_not_plain_data" },
        .{ src ++ "struct H<T> { a: T, b: u8 } impl<T: Plain> Plain for H<T> {}", "layout_depends_on_parameter" },
        .{ src ++ "union U<T> { a: T, b: [T; 2] } impl<T: Plain> Plain for U<T> {}", "layout_depends_on_parameter" },
        .{ src ++ "impl<T: Plain> Plain for Cell<T> {}", "interior_mutability" },
        .{ src ++ "enum E { A, B } impl Plain for E {}", "enum_is_not_plain_data" },
        .{ src ++ "impl Plain for bool {}", "raw_bytes_need_a_struct" },
        .{ src ++ "struct H { a: u8 } fn f(h: H) { plain(h) }", "unsatisfied_bound" },
        // Zero bytes.
        .{ src ++ "struct H { a: bool, b: u64, c: *const H, d: (char, u8) } impl Zero for H {} fn f(h: H) { zero(h) }", null },
        .{ src ++ "struct H<T> { a: T, b: u8 } impl<T: Zero> Zero for H<T> {}", null },
        .{ src ++ "#[repr(u8)] enum E { A = 1, B(u8) = 0 } impl Zero for E {}", null },
        .{ src ++ "enum E<'a> { None, Some(&'a u8) } impl<'a> Zero for E<'a> {}", null },
        .{ src ++ "enum E { A, B(bool) } impl Zero for E {}", null },
        .{ src ++ "struct H<'a> { a: &'a u8 } impl<'a> Zero for H<'a> {}", "field_is_not_zeroable" },
        .{ src ++ "enum E { A = 1, B = 2 } impl Zero for E {}", "no_variant_at_zero" },
        .{ src ++ "enum E { A(fn()), B(u8) } impl Zero for E {}", "field_is_not_zeroable" },
        .{ src ++ "enum E<T> { A, B(T) } impl<T> Zero for E<T> {}", "layout_depends_on_parameter" },
    };
    try each(.rust2024, &both);
    try each(.blaze, &both);
}

test "rust.safety a function that became unsafe in 2024 is called as before by older source" {
    const src =
        \\#[rustc_deprecated_safe_2024(audit_that = "x")] unsafe fn late() {} unsafe fn always() {}
        \\
    ;
    const older = [_]Case{
        .{ src ++ "fn f() { late() }", null },
        .{ src ++ "fn f() { unsafe { late() } }", null },
        .{ src ++ "fn f() { always() }", "needs_unsafe" },
        .{ src ++ "fn f() { let g = late; g() }", null },
    };
    try each(.rust2015, &older);
    try each(.rust2021, &older);
    try each(.rust2024, &.{.{ src ++ "fn f() { late() }", "needs_unsafe" }});
}

test "rust.contracts slot transfer requires a proved direction" {
    const caller =
        \\fn caller(i: usize, n: usize) -> usize { if i < n { resize(n) - i } else { 0 } }
        \\#[lang="panic"] fn failed(_: &'static str) -> ! { loop {} }
    ;
    try each(.blaze, &.{
        .{ caller ++ "#[blaze::ensures(|out| *out >= n)] fn resize(n: usize) -> usize { n }", null },
        .{ caller ++ "#[blaze::ensures(|out| *out >= n)] fn resize(n: usize) -> usize { 0 }", "arithmetic_may_overflow" },
        .{ caller ++ "#[blaze::ensures(|out| *out <= n)] fn resize(n: usize) -> usize { 0 }", "arithmetic_may_overflow" },
    });
}

test "rust.contracts only a proved return bound removes caller arithmetic checks" {
    const caller =
        \\fn caller(n: u8) -> u8 { small(n) + 1 }
        \\#[lang="panic"] fn failed(_: &'static str) -> ! { loop {} }
    ;
    try each(.blaze, &.{
        .{ caller ++ "#[blaze::ensures(|out| *out < 10)] fn small(n: u8) -> u8 { n % 10 }", null },
        .{ caller ++ "#[blaze::ensures(|out| *out < 10)] fn small(n: u8) -> u8 { n }", "arithmetic_may_overflow" },
    });
}

test "rust.contracts a tested return bound leaves caller overflow possible" {
    const caller =
        \\fn caller(n: i32) -> i32 { small(n) + 1 }
        \\#[lang="panic"] fn failed(_: &'static str) -> ! { loop {} }
    ;
    const callee = "fn small(n: i32) -> i32 { if n == 0 { 1 } else { 2 } }";
    try each(.blaze, &.{
        .{ caller ++ callee, "arithmetic_may_overflow" },
        .{ caller ++ "#[blaze::ensures(|out| *out < 3)] " ++ callee, "arithmetic_may_overflow" },
    });
}

test "rust.ext_safe named lengths use the slice proof" {
    const pair = "#[lang=\"panic\"] fn failed(_: &'static str) -> ! { loop {} } fn pair(xs: [u8; n], ys: [u8; n]) -> usize { n } ";
    try each(.blaze2027, &.{
        .{ pair ++ "fn f(xs: [u8], ys: [u8]) -> usize { if xs.len() == ys.len() { pair(xs, ys) } else { 0 } }", null },
        .{ pair ++ "fn f(xs: [u8], ys: [u8]) -> usize { pair(xs, ys) }", "length_mismatch" },
        .{ pair ++ "fn f(xs: [u8; 4], ys: [u8; 4]) -> usize { pair(xs, ys) }", null },
        .{ pair ++ "fn f(xs: [u8; n], ys: [u8; n], i: 0..xs.len()) -> u8 / {} { ys[i] }", null },
        .{ pair ++ "fn f(xs: [u8; 4], ys: [u8; 3]) -> usize { pair(xs, ys) }", "length_mismatch" },
        .{ pair ++ "fn same(xs: [u8; n]) -> [u8; n] { xs } fn f(xs: [u8]) -> usize { pair(xs, same(xs)) }", null },
        .{ "fn wrong(xs: [u8; n], ys: [u8]) -> [u8; n] { ys }", "length_mismatch" },
        .{ "fn f(xs: [u8; n]) {}", "length name" },
        .{ "fn f(xs: [u8; n], n: usize) {}", "length clashes" },
        .{ "const SIZE: usize = 3; fn f(xs: [u8; SIZE]) {}", null },
    });
}

test "rust.ext_safe iterator zip checks remaining counts" {
    const iter =
        \\#[lang="iterator"] trait Walk: Sized { fn zip(move self, move other: Self) {} }
        \\#[lang="Range"] type Span<T>(start: T, end: T)
        \\impl Walk for Span<usize> {}
    ;
    try each(.blaze2027, &.{
        .{ iter ++ "fn f(n: usize) { (0usize..n).zip(0usize..n); }", null },
        .{ iter ++ "fn f(n: usize, m: usize) { (0usize..n).zip(0usize..m); }", "length_mismatch" },
        .{ iter ++ "fn f(n: usize, m: usize) { (0usize..n).zip_shortest(0usize..m); }", null },
        .{ "type Own() impl Own { fn zip(self, other: Own) {} } fn f(a: Own, b: Own) { a.zip(b); }", null },
    });
}

test "rust.ext_safe a collection result proves its count" {
    const library =
        \\type Batch<T>(item: T, count: usize)
        \\#[lang="blaze_counted"] fn fill(move item: u8, count: usize) -> Batch<u8> { Batch(item: item, count: count) }
        \\#[lang="blaze_preserves_count"] fn project(move xs: Batch<u8>) -> Batch<u8> { xs }
    ;
    try each(.blaze2027, &.{
        .{ library ++ "fn f(xs: [u8; n]) -> Batch<u8; n> { fill(0, n) }", null },
        .{ library ++ "fn f(xs: [u8; n]) -> Batch<u8; n> { project(fill(0, n)) }", null },
        .{ library ++ "fn f(xs: [u8; n]) -> Batch<u8; n> { fill(0, 4) }", "length_mismatch" },
    });
}
