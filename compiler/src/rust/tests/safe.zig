const std = @import("std");
const rust = @import("../mod.zig");
const t = std.testing;
const Edition = rust.ids.Edition;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;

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

    fn read(_: Allocator, _: []const u8) anyerror![]const u8 {
        return source;
    }
};

/// The first fault of any function body, or null when all are accepted.
fn judge(a: Allocator, src: []const u8, edition: Edition) !?[]const u8 {
    var kept: Kept = .{};
    return counted(a, src, edition, &kept);
}

/// What is left in the function bodies: the checks, and the operations that also compute whether they overflow.
const Kept = struct { checks: usize = 0, flags: usize = 0 };

fn counted(a: Allocator, src: []const u8, edition: Edition, kept: *Kept) !?[]const u8 {
    Input.source = try mem.concat(a, u8, &.{ src, if (edition == .blaze2027) lang2027 else lang });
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
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "safe.rs",
        .read = Input.read,
        .edition = edition,
    });
    if (names.faults().len != 0) return names.faults()[0].text;
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        global,
        &.{&names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    for (0..names.rows.len) |i| {
        @import("../items/check.zig").wellFormed(&q, .{ .crate = 0, .index = @intCast(i) }) catch {};
    }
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
        const out = try rust.flow.runWithItems(
            a,
            ts,
            &q,
            &cache,
            &h,
            &typed,
            try rust.types.fold.erase(ts, terms[terms.len - 1].term()),
            edition,
            false,
        );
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
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const found = judge(arena.allocator(), case[0], edition) catch |err| {
            debug.print("{s}\n{s}\n", .{ case[0], @errorName(err) });
            return err;
        };
        const same = if (case[1]) |want| found != null and mem.startsWith(u8, found.?, want) else found == null;
        if (same) continue;
        debug.print("{s}\nwant {?s}\ngot {?s}\n", .{ case[0], case[1], found });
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
    try each(
        .rust2021,
        &.{ .{ plain, null }, .{ callees ++ "fn f() -> i32 { unsafe { at(); foreign(); plain() } }", null } },
    );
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
        "#[blaze::nopanic] fn f(s: &[u8; 16], i: usize) -> u8 { s[(i & 15) ^ 9] }",
        "#[blaze::nopanic] fn f(x: u8, y: u8) -> u8 { ((x & 63) ^ (y & 127)) + 128 }",
        "#[blaze::nopanic] fn f(a: u8, b: u8) -> u8 { if a < 100 && b < 100 { a + b } else { 0 } }",
        "#[blaze::nopanic] fn f(a: usize, b: usize) -> usize { if b <= a { a - b } else { b - a } }",
        "#[blaze::nopanic] fn f(a: u32, b: u32) -> u32 { if b == 0 { return 0; } a / b + 0 }",
        "#[blaze::nopanic] fn f(a: u32) -> u32 { (a & 7) * 9 + a % 10 }",
        "#[blaze::nopanic] fn f(a: u32) -> u32 { a >> 3 }",
        "#[blaze::nopanic] fn f(s: &[u8], i: usize) -> u8 { if i < s.len() { s[i] } else { 0 } }",
        "#[blaze::nopanic] fn f(s: &[u8; 8], i: usize) -> u8 { s[i % 8] }",
        "#[blaze::nopanic] fn f(s: &[u8]) -> usize { let mut i = 0; let mut n = 0; while i < s.len() { if s[i] == 0 { n = i; } i += 1; } n }",
        // Binary search: the midpoint neither overflows nor leaves the slice.
        "#[blaze::nopanic] fn f(s: &[u8], x: u8) -> usize { let mut lo = 0; let mut hi = s.len(); while lo < hi { let mid = lo + (hi - lo) / 2; if s[mid] < x { lo = mid + 1; } else { hi = mid; } } lo }",
        "struct P { at: usize, end: usize } #[blaze::nopanic] fn f(p: &mut P) -> usize { if p.at < p.end { p.at += 1; p.end - p.at } else { 0 } }",
    };
    const refused = [_]Case{
        .{ "#[blaze::nopanic] fn f(a: u8, b: u8) -> u8 { a + b }", "arithmetic_may_overflow" },
        .{ "#[blaze::nopanic] fn f(a: usize, b: usize) -> usize { a - b }", "arithmetic_may_overflow" },
        .{
            "#[blaze::nopanic] fn f(a: u8, b: u8) -> u8 { if a < 200 && b < 100 { a + b } else { 0 } }",
            "arithmetic_may_overflow",
        },
        .{ "#[blaze::nopanic] fn f(a: i32) -> i32 { -a }", "arithmetic_may_overflow" },
        .{ "#[blaze::nopanic] fn f(a: u32, b: u32) -> u32 { a << b }", "arithmetic_may_overflow" },
        .{ "#[blaze::nopanic] fn f(a: u32, b: u32) -> u32 { a / b }", "divisor_may_be_zero" },
        .{
            "#[blaze::nopanic] fn f(a: i32, b: i32) -> i32 { if b != 0 { a / b } else { 0 } }",
            "arithmetic_may_overflow",
        },
        .{ "#[blaze::nopanic] fn f(s: &[u8], i: usize) -> u8 { s[i] }", "index_may_be_outside" },
        .{ "#[blaze::nopanic] fn f(s: &[u8; 15], i: usize) -> u8 { s[(i & 15) ^ 9] }", "index_may_be_outside" },
        .{
            "#[blaze::nopanic] fn f(s: &[u8], i: usize) -> u8 { if i <= s.len() { s[i] } else { 0 } }",
            "index_may_be_outside",
        },
        .{
            "#[blaze::nopanic] fn f(s: &[u8], mut i: usize) -> u8 { if i < s.len() { i += 1; s[i] } else { 0 } }",
            "index_may_be_outside",
        },
        .{
            "#[blaze::nopanic] fn f(s: &[u8]) -> u8 { let mut i = 0; let mut n = 0; while i < 10 { n = s[i]; i += 1; } n }",
            "index_may_be_outside",
        },
        .{
            "#[blaze::nopanic] fn f(n: u32) -> u8 { let mut i = 0; let mut k: u8 = 0; while i < n { k += 1; i += 1; } k }",
            "arithmetic_may_overflow",
        },
        .{
            "struct P { at: usize, end: usize } #[blaze::nopanic] fn f(p: &mut P) -> usize { if p.at < p.end { let q = &mut *p; q.end = 0; p.end - p.at } else { 0 } }",
            "arithmetic_may_overflow",
        },
        .{
            "struct P { at: usize, end: usize } #[blaze::nopanic] fn f(p: *mut P, q: &mut P) -> usize { if q.at < q.end { unsafe(ptr) { (*p).end = 0; } q.end - q.at } else { 0 } }",
            "arithmetic_may_overflow",
        },
        .{
            "#[blaze::nopanic] fn f(mut n: usize, s: &[u8]) -> u8 { if n < s.len() { let r = &mut n; *r = 100; s[n] } else { 0 } }",
            "index_may_be_outside",
        },
        // The check is older than the write through the pointer.
        .{
            "fn g(_: &mut usize) {} #[blaze::nopanic] fn f(s: &[u8], mut i: usize) -> u8 { if i < s.len() { g(&mut i); s[i] } else { 0 } }",
            "index_may_be_outside",
        },
        .{
            "struct P { at: usize, end: usize } fn g(_: &mut P) {} #[blaze::nopanic] fn f(p: &mut P) -> usize { if p.at < p.end { g(p); p.end - p.at } else { 0 } }",
            "arithmetic_may_overflow",
        },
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
        .{ "#[blaze::limit(panic)] fn f(a: i32) -> i32 { -a }", may },
        .{ "fn f(a: u32, b: u32) -> u32 / {} { a << b }", may },
        .{ "fn f(a: u8, b: u8) -> u8 / {} { if a < 100 && b < 100 { a + b } else { 0 } }", null },
        .{ "fn f(n: usize) / {} { let mut i = 0; while i < n { i += 1; } }", null },
    });
    // What a reference leads to is never larger than `isize::MAX` bytes. A raw pointer says nothing, no more do
    // elements without a size or of a type that the caller picks.
    try each(.blaze2027, &.{
        .{ "fn f(s: &[u8]) -> usize / {} { s.len() * 2 + 1 }", null },
        .{ "fn f(s: &[u8], t: &[u8]) -> usize / {} { s.len() + t.len() }", null },
        .{ "fn f(s: &[u32]) -> usize / {} { s.len() * 8 }", null },
        .{ "fn f(s: &[(u32, u64)]) -> usize / {} { s.len() * 24 }", null },
        .{ "type Pair(a: u64, b: &'static u8) fn f(s: &[Pair]) -> usize / {} { s.len() * 32 }", null },
        .{ "fn f(s: &[u8]) -> usize / {} { s.len() * 3 }", may },
        .{ "fn f(s: &[u32]) -> usize / {} { s.len() * 9 }", may },
        .{ "fn f(s: &[()]) -> usize / {} { s.len() + 1 }", may },
        .{ "fn f<T>(s: &[T]) -> usize / {} { s.len() + 1 }", may },
        .{ "type Odd<T>(a: T, b: ()) fn f(s: &[Odd<u64>]) -> usize / {} { s.len() + 1 }", may },
    });
    // The cast of an enum whose variants count from zero is below their number.
    const outside = "index_may_be_outside";
    const plain = "type Plain { A | B | C } impl Copy for Plain {} ";
    try each(.blaze2027, &.{
        .{ plain ++ "fn f(k: Plain, t: &[u8; 3]) -> u8 / {} { t[k as usize] }", null },
        .{ plain ++ "fn f(k: Plain) -> u8 / {} { k as u8 + 253 }", null },
        .{ plain ++ "fn f(k: Plain, t: &[u8; 2]) -> u8 / {} { t[k as usize] }", outside },
        .{ plain ++ "fn f(k: Plain) -> u8 / {} { k as u8 + 254 }", may },
        .{
            "type Plain { A = 1 | B = 2 | C = 3 } impl Copy for Plain {} fn f(k: Plain, t: &[u8; 3]) -> u8 / {} { t[k as usize] }",
            outside,
        },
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
        .{
            "fn f(a: [u32]) -> u32 { let mut sum = 0; let mut i = 0; while i < a.len() { sum += a[i]; i += 1; } sum }",
            .blaze2027,
            .{ .checks = 1, .flags = 1 },
        },
        .{ "fn f(n: usize) { let mut i = 0; while i < n { i += 1; } }", .blaze2027, .{} },
        .{ "fn f(a: u32, b: u32) -> u32 { a + b }", .blaze2027, .{ .checks = 1, .flags = 1 } },
        // Overflow checks are off in this build, which only Rust's editions follow.
        .{ next ++ "fn f(a: &[u32]) -> u32" ++ body, .rust2021, .{} },
        .{ "fn f(a: u32, b: u32) -> u32 { a + b }", .rust2021, .{} },
        .{
            "fn f(a: &[u32]) -> u32 { let mut sum = 0; let mut i = 0; while i < a.len() { sum += a[i]; i += 1; } sum }",
            .rust2021,
            .{},
        },
        .{
            "fn f(a: &[u32]) -> u32 { let mut sum = 0; let mut i = 0; while i <= a.len() { sum += a[i]; i += 1; } sum }",
            .rust2021,
            .{ .checks = 1 },
        },
        .{ "fn f(a: &[u8], i: usize) -> u8 { if i + 1 < a.len() { a[i] } else { 0 } }", .rust2021, .{ .checks = 1 } },
        .{ "fn f(a: &[u8], i: usize) -> u8 { if i < a.len() { a[i] } else { 0 } }", .rust2021, .{} },
        .{ "fn f(a: usize, b: usize) -> usize { if b == 0 { 0 } else { a / b } }", .rust2021, .{} },
        // A distance goes by the width where nothing checks it, so `x >> 64` is `x`. The least number is its own
        // opposite.
        .{
            "fn f(t: &[u8; 16], x: usize, n: usize) -> u8 { if n < 60 || n > 63 { return 0; } t[x >> n] }",
            .rust2024,
            .{},
        },
        .{
            "fn f(t: &[u8; 16], x: usize, n: usize) -> u8 { if n < 60 || n > 64 { return 0; } t[x >> n] }",
            .rust2024,
            .{ .checks = 1 },
        },
        .{
            "fn f(t: &[u8; 10], x: i32) -> u8 { if x > 0 || x < -99 { return 0; } let n = -x; if n > 9 { return 0; } t[n as usize] }",
            .rust2024,
            .{},
        },
        .{
            "fn f(t: &[u8; 10], x: i32) -> u8 { if x > 0 { return 0; } let n = -x; if n > 9 { return 0; } t[n as usize] }",
            .rust2024,
            .{ .checks = 1 },
        },
        // A claim of the source is no proof, and neither is what a raw pointer may have changed.
        .{
            "unsafe fn assume(_: bool) {} fn f(a: &[u8], i: usize) -> u8 { unsafe { assume(i < a.len()) }; a[i] }",
            .rust2021,
            .{ .checks = 1 },
        },
        .{
            "fn f(a: &[u8; 4], n: usize) -> u8 { let mut i = 1; let p = &raw mut i; unsafe { *p = n; } a[i] }",
            .rust2021,
            .{ .checks = 1 },
        },
        .{
            "fn f(a: &[u8; 4], n: usize) -> u8 { let mut i = 1; let mut k = 2; let p = &raw mut k; unsafe { *p = n; } a[i] }",
            .rust2021,
            .{},
        },
        // Both fields of the union are the same bytes.
        .{
            "union U { a: usize, b: usize } fn f(t: &[u8; 4], n: usize) -> u8 { let mut u = U { a: 9 }; u.a = 1; u.b = n; t[unsafe { u.a }] }",
            .rust2021,
            .{ .checks = 1 },
        },
        .{
            "struct U { a: usize, b: usize } fn f(t: &[u8; 4], n: usize) -> u8 { let mut u = U { a: 9, b: 9 }; u.a = 1; u.b = n; t[u.a] }",
            .rust2021,
            .{},
        },
        // A promise not to panic is proved in Rust's editions too. What is not proved keeps its check, and the effects
        // refuse it.
        .{
            "#[blaze::limit(panic)] fn f(s: &[u8], i: usize) -> u8 { if i < s.len() { s[i] } else { 0 } }",
            .rust2024,
            .{},
        },
        .{ "#[blaze::limit(panic)] fn f(s: &[u8], i: usize) -> u8 { s[i] }", .rust2024, .{ .checks = 1 } },
    };
    for (counts) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        errdefer debug.print("{s}\n", .{case[0]});
        var kept: Kept = .{};
        try t.expectEqual(null, try counted(arena.allocator(), case[0], case[1], &kept));
        try t.expectEqual(case[2], kept);
    }
}

test "rust.ext_safe an older edition keeps the check of what may have changed or wrapped" {
    const cell =
        "#[lang=\"unsafe_cell\"] struct Hole<T> { v: T } struct Cell<T> { v: Hole<T> } fn poke<T>(_: &T) {} fn read(_: &Cell<usize>) -> usize { 0 } ";
    const calls =
        "fn set(_: *mut usize) {} struct Keep { p: *mut usize } impl Keep { fn write(&self) { unsafe { *self.p = 9 } } } static mut N: usize = 0; fn other() {} ";
    const rows = [_]struct { []const u8, usize }{
        // A raw pointer made from a `&mut` that lives on.
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let r = &mut n; let p = r as *mut usize; if *r < 4 { set(p); a[*r] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let r = &mut n; let p = r as *mut usize; if *r < 4 { unsafe { *p = 9 }; a[*r] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], r: &mut usize) -> u8 { let p = r as *mut usize; if *r < 4 { unsafe { *p = 9 }; a[*r] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let r = &mut n; let k = Keep { p: r as *mut usize }; if *r < 4 { k.write(); a[*r] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let k = Keep { p: &raw mut n }; if n < 4 { k.write(); a[n] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let k = Keep { p: &raw mut n }; if n < 4 { unsafe { *k.p = 9 }; a[n] } else { 0 } }",
            1,
        },
        .{
            calls ++
                "fn f(a: &[u8; 4], mut n: usize) -> u8 { let r = &mut n; let p = r as *mut usize; if *r < 4 { a[*r] } else { 0 } }",
            0,
        },
        // The same of a slice. Its elements are not followed, so the first subscript has its check as well.
        .{
            calls ++
                "fn ptr(_: &mut [usize]) -> *mut usize { loop {} } fn f(a: &[u8; 4], s: &mut [usize]) -> u8 { let p = ptr(s); if s[0] < 4 { unsafe { *p = 9 }; a[s[0]] } else { 0 } }",
            3,
        },
        .{
            calls ++
                "fn ptr(_: &mut [usize]) -> *mut usize { loop {} } fn f(a: &[u8; 4], s: &mut [usize; 2]) -> u8 { let p = ptr(s); if s[0] < 4 { unsafe { *p = 9 }; a[s[0]] } else { 0 } }",
            1,
        },
        // A static that anyone may write.
        .{ calls ++ "fn f(a: &[u8; 4]) -> u8 { unsafe { if N < 4 { other(); a[N] } else { 0 } } }", 1 },
        .{
            calls ++ "fn f(a: &[u8; 4]) -> u8 { unsafe { if N < 4 { let p = &raw mut N; *p = 9; a[N] } else { 0 } } }",
            1,
        },
        // A cell deeper in.
        .{ cell ++ "fn f(a: &[u8; 4], x: &Hole<usize>) -> u8 { if x.v < 4 { poke(x); a[x.v] } else { 0 } }", 1 },
        .{
            cell ++
                "fn f(a: &[u8; 4], x: &(Cell<usize>, usize)) -> u8 { if x.0.v.v < 4 { poke(x); a[x.0.v.v] } else { 0 } }",
            1,
        },
        .{
            cell ++ "fn f(a: &[u8; 4], x: &(Cell<usize>, usize)) -> u8 { if x.1 < 4 { poke(x); a[x.1] } else { 0 } }",
            0,
        },
        .{
            cell ++
                "fn f(a: &[u8; 4], x: &[Cell<usize>; 2]) -> u8 { if x[0].v.v < 4 { poke(x); a[x[0].v.v] } else { 0 } }",
            1,
        },
        .{
            cell ++
                "enum E { A(Cell<usize>), B } fn f(a: &[u8; 4], x: &E) -> u8 { match x { E::A(c) => if c.v.v < 4 { poke(x); a[c.v.v] } else { 0 }, E::B => 0 } }",
            1,
        },
        // A `&usize` into a cell, which only the source that declares the cell can make: nothing may write there while
        // it is used.
        .{
            cell ++
                "enum E { A(Hole<usize>), B } fn f(a: &[u8; 4], x: &E) -> u8 { match x { E::A(Hole { v }) => if *v < 4 { poke(x); a[*v] } else { 0 }, E::B => 0 } }",
            0,
        },
        .{
            cell ++ "fn f(a: &[u8; 4], x: &Cell<usize>) -> u8 { if read(x) < 4 { poke(x); a[read(x)] } else { 0 } }",
            1,
        },
        // A distance of 64 is one of 0.
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { let m = (1usize << n) - 1; a[m] }", 1 },
        .{
            "fn f(a: &[u8; 4], n: usize) -> u8 { if n < 2 { return 0; } if n > 64 { return 0; } let m = 1usize << n; if m > 7 { return 0; } a[m - 4] }",
            1,
        },
        .{
            "fn f(a: &[u8; 4], n: usize) -> u8 { if n < 2 { return 0; } if n > 63 { return 0; } let m = 1usize << n; if m > 7 { return 0; } a[m - 4] }",
            0,
        },
        .{ "fn f(a: &[u8; 1], n: usize) -> u8 { if n > 64 { return 0; } let m = 1usize << n; a[m - 1] }", 1 },
        .{ "fn f(a: &[u8; 1], n: i32) -> u8 { let m = 1usize << n; a[m - 1] }", 1 },
        .{ "fn f(a: &[u8; 8], n: usize) -> u8 { if n > 2 { return 0; } a[1usize << n] }", 0 },
        // What a cast cuts off, and sums that wrap.
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { if n as u8 as usize > 3 { return 0; } a[n] }", 1 },
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { let k = n as u8 as usize; if k > 3 { return 0; } a[k] }", 0 },
        .{ "fn f(a: &[u8; 4], n: i64) -> u8 { if n > 3 { return 0; } a[n as usize] }", 1 },
        .{ "fn f(a: &[u8; 4], n: i64) -> u8 { if n > 3 { return 0; } if n < 0 { return 0; } a[n as usize] }", 0 },
        .{
            "fn f(a: &[u8; 4], n: usize) -> u8 { if n < 4 { return 0; } let k = n + 1; if k > 4 { return 0; } a[k] }",
            1,
        },
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { if n + 1 > 4 { return 0; } a[n] }", 1 },
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { if n > 4 { return 0; } a[n - 1] }", 1 },
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { if n > 4 { return 0; } if n == 0 { return 0; } a[n - 1] }", 0 },
        .{ "fn f(a: &[u8; 4]) -> u8 { let n = 18446744073709551615usize; a[n + 1] }", 1 },
        .{ "fn f(a: &[u8; 4], n: u8) -> u8 { if n < 253 { return 0; } a[(n + 3) as usize] }", 1 },
        .{ "fn f(a: &[u8; 4], n: usize) -> u8 { if n * 2 > 6 { return 0; } a[n] }", 1 },
        // The quotient has a check in every edition. The negation has none.
        .{
            "fn f(a: &[u8; 4], n: i8) -> u8 { let k = n / -1; if k > 3 { return 0; } if k < 0 { return 0; } a[k as usize] }",
            1,
        },
        .{
            "fn f(a: &[u8; 4], n: i32) -> u8 { if n > 0 { return 0; } let k = -n; if k > 3 { return 0; } a[k as usize] }",
            1,
        },
        // A counter that goes past its end.
        .{
            "impl usize { fn wrapping_add(self, _: usize) -> usize { self } } fn f(a: &[u8; 4], n: usize) { let mut i = 0usize; while i != n { a[i]; i = i.wrapping_add(3); } }",
            1,
        },
        .{ "fn f(a: &[u8; 4], n: usize) { let mut i = 0usize; while i != n { a[i]; i = i + 3; } }", 1 },
        .{ "fn f(a: &[u8; 4]) { let mut i = 0usize; while i != 4 { a[i]; i = i + 3; } }", 1 },
        .{
            "fn f(a: &[u8], n: usize) { let mut i = 0usize; while i < n { if i >= a.len() { return; } a[i]; i = i + 3; } }",
            0,
        },
        .{
            "fn f(a: &[u8; 9], n: usize) { let mut i = 5usize; while i > 4 { if i > 8 { return; } a[i]; i = i - 1; } a[i]; }",
            0,
        },
        .{ "fn f(a: &[u8; 9], n: usize) { let mut i = n; while i < 9 { a[i]; i = i - 1; } a[i]; }", 1 },
    };
    for ([_]Edition{ .rust2021, .rust2024 }) |edition| {
        for (rows) |case| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            var kept: Kept = .{};
            errdefer debug.print("{t} {s}\n", .{ edition, case[0] });
            try t.expectEqual(null, try counted(arena.allocator(), case[0], edition, &kept));
            try t.expectEqual(case[1], kept.checks);
        }
    }
}

test "rust.ext_safe a proof that takes too many steps leaves an older edition its checks" {
    for ([_]struct { loops: usize, checks: u32 }{
        .{ .loops = 2, .checks = 0 },
        .{ .loops = 80, .checks = 240 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var text: std.Io.Writer.Allocating = .init(a);
        try text.writer.writeAll("fn f(a: &[u32; 4], b: &[u32]) -> u32 { let mut h = 0; let mut i = 0; ");
        for (0..case.loops) |_| {
            try text.writer.writeAll("i = 0; while i < 4 && i < b.len() { if a[i] < b[i] { h = h ^ a[i]; } i += 1; } ");
        }
        try text.writer.writeAll("h }");
        var kept: Kept = .{};
        try t.expectEqual(null, try counted(a, text.written(), .rust2024, &kept));
        try t.expectEqual(case.checks, kept.checks);
    }
}

test "rust.ext_safe short circuit guards constrain the values actually read" {
    const overflow = "arithmetic_may_overflow";
    try each(.blaze, &.{
        .{ "#[blaze::nopanic] fn f(n: u32) -> u32 { if n == 0 || n > 24 { return 0; } (1u32 << n) - 1 }", null },
        .{ "#[blaze::nopanic] fn f(n: u32) -> u32 { if n == 0 || n > 32 { return 0; } (1u32 << n) - 1 }", overflow },
        .{ "#[blaze::nopanic] fn f(n: u32) -> u32 { if n == 0 || n >= 32 { return 0; } (2u32 << n) - 1 }", overflow },
        .{ "#[blaze::nopanic] fn f(n: u32, b: bool) -> u32 { if n < 3 || n > 40 || b { return 0; } n - 3 }", null },
        .{ "#[blaze::nopanic] fn f(n: u32, b: bool) -> u32 { if n >= 3 || b { n - 3 } else { 0 } }", overflow },
        .{
            "#[blaze::nopanic] fn f(a: usize, b: usize, c: usize) -> bool { if b <= a || b > c { return false; } b - a <= c - b }",
            null,
        },
        .{
            "#[blaze::nopanic] fn f(a: usize, b: usize, c: usize) -> bool { if b <= a || c > b { return false; } b - a <= c - b }",
            overflow,
        },
        .{
            "#[blaze::nopanic] fn f(s: &[u8], i: usize, b: bool) -> usize { if b || i >= s.len() { return 0; } i + 1 }",
            null,
        },
        // A slice of bytes is never longer than `isize::MAX`. One of values without a size can be.
        .{
            "#[blaze::nopanic] fn f(s: &[u8], i: usize, b: bool) -> usize { if b || i > s.len() { return 0; } i + 1 }",
            null,
        },
        .{
            "#[blaze::nopanic] fn f(s: &[()], i: usize, b: bool) -> usize { if b || i > s.len() { return 0; } i + 1 }",
            overflow,
        },
        .{
            "#[blaze::nopanic] fn f(s: &[u8], i: usize, b: bool) -> usize { if b && i > s.len() { return 0; } i + 1 }",
            overflow,
        },
        .{ "#[blaze::nopanic] fn f(mut n: usize) { while n != 0 { n -= 1; } }", null },
        .{ "#[blaze::nopanic] fn f(mut n: usize) { while n != 0 { n -= 2; } }", overflow },
        .{
            "#[blaze::nopanic] fn f(mut n: u8) -> u8 { if n == 0 || { n = 0; false } { return 0; } n - 1 }",
            "arithmetic_always_overflows",
        },
        .{
            "#[blaze::nopanic] fn f(mut n: u8) -> u8 { if n == 0 || n > 9 { return 0; } let p = &mut n; *p = 0; n - 1 }",
            overflow,
        },
        .{
            "fn clear(p: &mut u8) { *p = 0; } #[blaze::nopanic] fn f(mut n: u8) -> u8 { if n == 0 || n > 9 { return 0; } clear(&mut n); n - 1 }",
            overflow,
        },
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
        .{ widen ++ "#[blaze::nopanic] fn f(x: u16) -> u64 { u64::make(x) + 256 }", null },
        .{
            widen ++ "#[blaze::nopanic] fn f(x: u16) -> u64 { u64::make(x) + 18446744073709551615u64 }",
            "arithmetic_may_overflow",
        },
        .{ widen ++ "#[blaze::nopanic] fn f(x: u16) -> u32 { if u64::make(x) > 31 { return 0; } 1u32 << x }", null },
        .{
            widen ++ "#[blaze::nopanic] fn f(x: u16) -> u32 { if u64::make(x) > 32 { return 0; } 1u32 << x }",
            "arithmetic_may_overflow",
        },
        .{ convert ++ "#[blaze::nopanic] fn f(x: bool) -> u8 { u8::make(x) + 254 }", null },
        .{ convert ++ "#[blaze::nopanic] fn f(x: bool) -> u8 { u8::make(x) + 255 }", "arithmetic_may_overflow" },
        .{ convert ++ "#[blaze::nopanic] fn f(x: Flag) -> u8 { u8::make(x) + 1 }", "arithmetic_may_overflow" },
        .{
            "fn make(_: u16) -> u64 { 18446744073709551615 } #[blaze::nopanic] fn f(x: u16) -> u64 { make(x) + 256 }",
            "arithmetic_may_overflow",
        },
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
        .{
            next ++ "#[blaze::nopanic] fn f(s: &[u8]) -> u8 { let mut n = 0; for i in 0..s.len() { n = s[i]; } n }",
            null,
        },
        .{
            next ++ "#[blaze::nopanic] fn f(s: &[u8], k: usize) -> u8 { let mut n = 0; for i in 0..k { n = s[i]; } n }",
            "index_may_be_outside",
        },
        .{
            next ++
                "#[blaze::nopanic] fn f(s: &[u8]) -> usize { let mut n = 0; for i in 0..s.len() { n = s.len() - i; } n }",
            null,
        },
    });
}

test "rust.ext_safe a function with a row does not panic unless the row says so" {
    const mono = rust.mono;
    const head = mono.bounds_fixture[0..mem.indexOf(u8, mono.bounds_fixture, "#[lang=\"panic_bounds_check\"]").?];
    const tail = mono.bounds_fixture[mem.indexOf(u8, mono.bounds_fixture, "// Reduced").?..];
    const panics =
        "#[lang=\"panic_bounds_check\"] fn failed(_: usize, _: usize) -> ! / {panic, io, diverge, unbounded} { loop {} } #[unsafe(no_mangle)] pub extern \"C\" ";
    const cases = [_]struct { []const u8, bool }{
        .{
            "fn main() -> i32 / {panic, io, diverge, unbounded} { g(9) } fn g(i: usize) -> i32 / {panic, io, diverge, unbounded} { let a: [i32; 2] = [1i32, 2i32]; a[i] }",
            true,
        },
        .{ "fn main() -> i32 { g(9) } fn g(i: usize) -> i32 { let a: [i32; 2] = [1i32, 2i32]; a[i] }", true },
        .{
            "fn main() -> i32 / {} { g(9) } fn g(i: usize) -> i32 / {panic, io, diverge, unbounded} { let a: [i32; 2] = [1i32, 2i32]; a[i] }",
            false,
        },
        .{ "fn main() -> i32 { g(9) } fn g(i: usize) -> i32 { let a: [i32; 2] = [1i32, 2i32]; a[i % 2] }", true },
    };
    for (cases) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const result = rust.compile.singleEdition(
            a,
            try mem.concat(a, u8, &.{ head, panics, case[0], tail }),
            null,
            &out,
            .blaze,
        );
        errdefer debug.print("{s}\n{s}\n", .{ case[0], out.said.fault orelse "" });
        if (case[1]) try result else {
            try t.expectError(error.EffectViolation, result);
            try t.expect(mem.indexOf(u8, out.said.fault.?, "panic") != null);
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
fn ends(a: Allocator, source: []const u8) !u8 {
    return endsHolding(a, source, "");
}

/// `words` are in the data of the program.
fn endsHolding(a: Allocator, source: []const u8, words: []const u8) !u8 {
    const fork = @import("../../codegen/executable_memory.zig").fork;
    var out: rust.mono.Product = .{};
    errdefer debug.print("{s}\n{s}\n", .{ source, out.said.fault orelse "" });
    const main = "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }";
    try rust.compile.singleEdition(a, try mem.concat(a, u8, &.{ stopping, source, main }), null, &out, .blaze2027);
    if (mem.indexOf(u8, out.module.rodata.items, words) == null) return error.NoSuchWords;
    for (out.module.functions.items) |*f| _ = try @import("../../ir/opt.zig").optimizeFunc(a, f);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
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
        .{
            "fn count(n: u32) -> i32 { let mut k = 0; let mut i = 0; while i < n { k += 3; i += 1; } k } fn run() -> i32 { count(12) + 1 }",
            37,
        },
        .{
            "fn count(n: u32) -> u8 { let mut k: u8 = 250; let mut i = 0; while i < n { k += 1; i += 1; } k } fn run() -> i32 { count(6) as i32 }",
            101,
        },
        .{
            "fn count(n: u32) -> u8 { let mut k: u8 = 250; let mut i = 0; while i < n { k += 1; i += 1; } k } fn run() -> i32 { count(5) as i32 }",
            255,
        },
        .{ "fn g(a: usize, b: usize) -> usize { a - b } fn run() -> i32 { g(3, 4); 0 }", 101 },
        .{ "fn g(a: i32) -> i32 { a * a } fn run() -> i32 { g(65536); 0 }", 101 },
        .{ "fn g(a: i32) -> i32 { -a } fn run() -> i32 { g(-2147483648); 0 }", 101 },
        .{ "fn g(a: i32, b: u32) -> i32 { a << b } fn run() -> i32 { g(1, 32); 0 }", 101 },
        .{ "fn g(a: i32, b: u32) -> i32 { a >> b } fn run() -> i32 { g(1, 32); 0 }", 101 },
    };
    for (cases) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try ends(arena.allocator(), case[0]));
    }
}

test "rust.contracts a condition compares what a mutable loan holds with what it held on entry" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const list =
        "#[lang=\"panic\"] fn broken(_: &'static str) -> ! { stop() } type List(n: i32) impl List { fn len(self) -> i32 { self.n } } ";
    const run = " fn run() -> i32 { let mut v = List(n: 3); grow(mut v, 2); v.n }";
    for ([_]struct { []const u8, u8 }{
        .{ "fn grow(mut v: List, x: i32) ensures v.len() == before(v.len()) + x { v.n += x; }", 5 },
        .{ "fn grow(mut v: List, x: i32) ensures v.len() == before(v.len()) + 1 { v.n += x; }", 101 },
        // Without `before` the condition reads what there is at the end.
        .{ "fn grow(mut v: List, x: i32) ensures v.len() == v.len() + 1 { v.n += x; }", 101 },
        // An early exit, and two values.
        .{
            "fn grow(mut v: List, x: i32) ensures v.n - before(v.n) == before(x) { if x == 2 { v.n = 5; return } v.n = 0; }",
            5,
        },
        // What it reads on entry comes after the requirements.
        .{ "fn grow(mut v: List, x: i32) requires x < 2 ensures v.n > before(v.n + 2147483647) { v.n += x; }", 101 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        errdefer debug.print("{s}\n", .{case[0]});
        try t.expectEqual(
            case[1],
            try ends(arena.allocator(), try mem.concat(arena.allocator(), u8, &.{ list, case[0], run })),
        );
    }
}

test "rust.contracts every exit checks a condition that is not proved" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const given =
        "#[lang=\"panic\"] fn broken(_: &'static str) -> ! { stop() } type Outcome<T, E> { #[lang=\"Ok\"] Ok(T) | #[lang=\"Err\"] Err(E) } type Bad() " ++
        "type Flow<B, C> { #[lang=\"Continue\"] Go(C) | #[lang=\"Break\"] Stop(B) } #[lang=\"Try\"] trait Try { type Output; type Residual; #[lang=\"branch\"] fn branch(move self) -> Flow<Self::Residual, Self::Output>; } " ++
        "#[lang=\"FromResidual\"] trait FromResidual<R> { #[lang=\"from_residual\"] fn from_residual(move r: R) -> Self; } type Failed<E>(E) " ++
        "impl<T, E> Try for Outcome<T, E> { type Output = T; type Residual = Failed<E>; fn branch(move self) -> Flow<Failed<E>, T> { match move self { Outcome::Ok(x) => Flow::Go(move x), Outcome::Err(e) => Flow::Stop(Failed(move e)) } } } " ++
        "impl<T, E> FromResidual<Failed<E>> for Outcome<T, E> { fn from_residual(move r: Failed<E>) -> Self { let Failed(e) = move r; Outcome::Err(move e) } } ";
    // The answer is outside the promise at one exit only: the tail, an early `return`, and the value of `T ! E`.
    const plain =
        "fn f(x: u32) -> u32 ensures result ^ 77 != 0 { if x == 4000001 { return 77 } if x == 4000002 { 77 } else { 5 } } ";
    const old =
        "#[blaze::ensures(|out| *out ^ 77 != 0)] fn f(x: u32) -> u32 { if x == 4000001 { return 77 } if x == 4000002 { 77 } else { 5 } } ";
    const fails =
        "fn f(x: u32) -> u32 ! Bad ensures result ^ 77 != 0 { if x == 4000001 { return 77 } if x == 4000003 { fail Bad() } if x == 4000002 { 77 } else { 5 } } " ++
        "fn g(x: u32) -> u32 ! Bad ensures result ^ 78 != 0 { f(x)? + 1 } fn h(x: u32) -> i32 { match g(x) { Outcome::Ok(n) => n as i32, Outcome::Err(_) => 9 } } ";
    const plain_run = "fn run() -> i32 { f(XX) as i32 }";
    const fails_run = "fn run() -> i32 { h(XX) }";
    for ([_]struct { []const u8, []const u8, []const u8, u8 }{
        .{ plain, plain_run, "1", 5 },
        .{ plain, plain_run, "4000001", 101 },
        .{ plain, plain_run, "4000002", 101 },
        .{ old, plain_run, "1", 5 },
        .{ old, plain_run, "4000001", 101 },
        .{ old, plain_run, "4000002", 101 },
        .{ fails, fails_run, "1", 6 },
        .{ fails, fails_run, "4000001", 101 },
        .{ fails, fails_run, "4000002", 101 },
        // Neither `fail` nor `?` has a value to speak of.
        .{ fails, fails_run, "4000003", 9 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s} {s}\n", .{ case[0], case[2] });
        const run = try mem.replaceOwned(u8, a, case[1], "XX", case[2]);
        const words = if (case[0].ptr == old.ptr)
            "contract failed in f: ensures |out| *out ^ 77 != 0"
        else
            "contract failed in f: ensures result ^ 77 != 0";
        try t.expectEqual(case[3], try endsHolding(a, try mem.concat(a, u8, &.{ given, case[0], run }), words));
    }
}

test "rust.ext_safe a shared subexpression pays for both visits even at the proof limit" {
    const terms = @import("../flow/range/terms.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var s: terms.Terms = .{ .a = arena.allocator() };
    var f: terms.Facts = .{};
    const x = try s.make(.{ .kind = .free, .lo = 0, .hi = 100 });
    try s.bound(&f, x, 1, 6);
    const twice = try s.op(.add, x, x, 0, 200);
    const four = try s.op(.add, twice, twice, 0, 400);
    // Seven visits. At six only the last x has its type's bounds.
    for ([_]u32{ 6, 7, 8 }) |budget| {
        for ([_]bool{ false, true }) |local| {
            s.fuel = if (local) budget else 20;
            s.left = if (local) 20 else budget;
            const want: terms.Range = if (budget == 6) .{ .lo = 3, .hi = 118 } else .{ .lo = 4, .hi = 24 };
            try t.expectEqual(want, s.range(&f, four, 3));
            try t.expectEqual(budget -| 7, @min(s.fuel, s.left));
            try t.expectEqual(@as(u32, 20) - @min(budget, 7), @max(s.fuel, s.left));
        }
    }
    s.ask();
    s.left = 100;
    try s.bound(&f, x, 4, 4);
    try t.expectEqual(terms.Range{ .lo = 16, .hi = 16 }, s.range(&f, four, 3));
    try t.expectEqual(terms.Range{ .lo = 0, .hi = 400 }, s.range(&f, four, 2));
    // The same term appears at two depths in one query. Only the second
    // occurrence of twice reaches the bound on x.
    const six = try s.op(.add, four, twice, 0, 600);
    try t.expectEqual(terms.Range{ .lo = 8, .hi = 408 }, s.range(&f, six, 3));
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
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var s: terms.Terms = .{ .a = arena.allocator() };
        const lo: i130 = if (round % 2 == 0) 0 else -4;
        const hi = lo + 7;
        var ids: [9]terms.Id = undefined;
        for (ids[0..3], 0..) |*id, i| id.* = try s.make(.{ .kind = .free, .a = @intCast(i), .lo = lo, .hi = hi });
        for (ids[3..5]) |*id| id.* = try s.int(r.intRangeAtMost(i8, @intCast(lo), @intCast(hi)));
        for (ids[5..], 5..) |*id, i| {
            id.* = try s.op(
                kinds[r.uintLessThan(usize, kinds.len)],
                ids[r.uintLessThan(usize, i)],
                ids[r.uintLessThan(usize, i)],
                lo,
                hi,
            );
        }
        var conds: [4]terms.Id = undefined;
        for (&conds) |*c| {
            c.* = try s.truth(
                tests[r.uintLessThan(usize, tests.len)],
                ids[r.uintLessThan(usize, 9)],
                ids[r.uintLessThan(usize, 9)],
            );
        }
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
            const at = [3]N{
                lo + @as(N, @intCast(n % 8)),
                lo + @as(N, @intCast(n / 8 % 8)),
                lo + @as(N, @intCast(n / 64)),
            };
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

fn value(
    s: *const @import("../flow/range/terms.zig").Terms,
    id: @import("../flow/range/terms.zig").Id,
    at: [3]i264,
) ?i264 {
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
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .A }", null },
        .{ src ++ "impl u8 { const TOP: u8 = 9; } #[blaze::nopanic] fn f() -> u8 { .TOP }", null },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .B(1) }", null },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .C { x: 1 } }", null },
        .{ src ++ "#[blaze::nopanic] fn f() -> P { .{ a: 1, b: 2 } }", null },
        .{ src ++ "#[blaze::nopanic] fn f() -> W { .{ e: .B(3), p: .ZERO } }", null },
        .{ src ++ "#[blaze::nopanic] fn f(c: bool) -> E { if c { .K } else { .made(2) } }", null },
        .{ src ++ "#[blaze::nopanic] fn f() { take(.A, &.B(2)); let e: E = .A; }", null },
        .{ src ++ "#[blaze::nopanic] fn f() -> G<i32> { .new(1) }", null },
        .{ src ++ "#[blaze::nopanic] fn f(e: E) -> bool { e == .A }", null },
        .{ src ++ "#[blaze::nopanic] fn f(e: &E) -> i32 { match e { .A => 0, .B(x) => *x, .C { x } => *x } }", null },
        .{ src ++ "#[blaze::nopanic] fn f(p: P) -> i32 { let .{ a, .. } = p; a }", null },
        .{ src ++ "struct D { a: i32, b: i32 = 2 } #[blaze::nopanic] fn f() -> D { .{ a: 1, .. } }", null },
        .{ src ++ "struct D<T> { a: T, b: i32 = 2 } #[blaze::nopanic] fn f() -> D<u8> { D { a: 1, .. } }", null },
        .{ src ++ "struct D { a: i32, b: i32 = 2 } #[blaze::nopanic] fn f() -> D { .{ b: 1, .. } }", "missing_field" },
        .{
            src ++ "macro_rules! m { ($e:expr) => { E::A }; (.A) => { 1 } } #[blaze::nopanic] fn f() -> i32 { m!(.A) }",
            null,
        },
        .{ src ++ "#[blaze::nopanic] fn f() { let e = .A; }", "write_the_type" },
        .{ src ++ "#[blaze::nopanic] fn f() { .A.go(); }", "write_the_type" },
        .{ src ++ "struct D { a: i32 = true }", "mismatched_types" },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .D }", "no_such_member" },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .hid() }", "no_such_member" },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .other() }", "mismatched_types" },
        .{ src ++ "#[blaze::nopanic] fn f() -> E { .{ x: 1 } }", "no_such_member" },
        .{ src ++ "#[blaze::nopanic] fn f() -> P { .{ a: 1 } }", "missing_field" },
        .{ src ++ "#[blaze::nopanic] fn f<T>() -> T { .A }", "no_such_member" },
        .{ src ++ "#[blaze::nopanic] fn f(e: E) { match e { .D => {} } }", "no_such_member" },
        .{ src ++ "#[blaze::nopanic] fn f(p: P) { let .A = p; }", "no_such_member" },
    };
    try each(.rust2024, &both);
    const small = "enum E { A, B } ";
    try each(.rust2015, &.{
        .{ small ++ "#[blaze::nopanic] fn f() { let e: E = .A; }", null },
        .{ small ++ "#[blaze::nopanic] fn f() { let e: E = .D; }", "no_such_member" },
    });
    try each(.blaze, &both);
    const back = src ++ "#[blaze::nopanic] fn f(c: bool) -> E { if c { return .A; } loop { break .B(1); } }";
    try each(.blaze, &.{.{ back, null }});
    try each(.rust2024, &.{.{ back, "" }});
}

/// Compiles `src` in the blaze edition and calls its `main`.
fn execute(a: Allocator, src: []const u8) !i32 {
    const mono = rust.mono;
    const head = mono.fixture[0..mem.indexOf(u8, mono.fixture, "fn leaf").?];
    var out: mono.Product = .{};
    errdefer debug.print("{s}\n{s}\n", .{ src, out.said.fault orelse "" });
    try rust.compile.singleEdition(
        a,
        try mem.concat(
            a,
            u8,
            &.{
                head,
                "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} impl Copy for i32 {}\n",
                src,
            },
        ),
        null,
        &out,
        .blaze,
    );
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
        var arena = heap.ArenaAllocator.init(t.allocator);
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
        .{
            src ++ "struct H { a: u32, b: [u16; 2] } impl Plain for H {} #[blaze::nopanic] fn f(h: H) { plain(h) }",
            null,
        },
        .{ src ++ "struct H { a: u8, b: u32, c: u16, d: u8 } impl Plain for H {}", null },
        .{ src ++ "#[repr(C, packed)] struct H { a: u8, b: u32 } impl Plain for H {}", null },
        .{ src ++ "const N: usize = 3; #[repr(C)] struct H { a: u8, b: [u8; N], c: i32 } impl Plain for H {}", null },
        .{
            src ++
                "struct H<T> { a: T, b: [T; 3], c: Ghost<T> } impl<T: Plain> Plain for H<T> {} #[blaze::nopanic] fn f(h: H<f32>) { plain(h) }",
            null,
        },
        .{ src ++ "union U { a: u32, b: f32 } impl Plain for U {}", null },
        .{ src ++ "#[blaze::nopanic] fn f(a: [u8; 4], b: f64) { plain(a); plain(b); plain(3) }", null },
        // Refused, each at its own cause.
        .{ src ++ "#[repr(C)] struct H { a: u8, b: u32 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "#[repr(C)] struct H { a: u32, b: u16 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "#[repr(align(4))] struct H { a: u8 } impl Plain for H {}", "padding_after_field" },
        .{ src ++ "union U { a: u32, b: u8 } impl Plain for U {}", "padding_after_field" },
        .{
            src ++
                "#[repr(align(4))] struct P { a: u32, b: u8, c: u8, d: u16 } struct H { a: P, b: bool } impl Plain for P {} impl Plain for H {}",
            "field_is_not_plain_data",
        },
        .{ src ++ "struct Even { a: u8 } struct H { a: Even } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H { a: *const u8 } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H { a: (u8, u8) } impl Plain for H {}", "field_is_not_plain_data" },
        .{ src ++ "struct H<T> { a: T } impl<T> Plain for H<T> {}", "field_is_not_plain_data" },
        .{ src ++ "struct H<T> { a: T, b: u8 } impl<T: Plain> Plain for H<T> {}", "layout_depends_on_parameter" },
        .{ src ++ "union U<T> { a: T, b: [T; 2] } impl<T: Plain> Plain for U<T> {}", "layout_depends_on_parameter" },
        .{ src ++ "impl<T: Plain> Plain for Cell<T> {}", "interior_mutability" },
        .{ src ++ "enum E { A, B } impl Plain for E {}", "enum_is_not_plain_data" },
        .{ src ++ "impl Plain for bool {}", "raw_bytes_need_a_struct" },
        .{ src ++ "struct H { a: u8 } #[blaze::nopanic] fn f(h: H) { plain(h) }", "unsatisfied_bound" },
        // Zero bytes.
        .{
            src ++
                "struct H { a: bool, b: u64, c: *const H, d: (char, u8) } impl Zero for H {} #[blaze::nopanic] fn f(h: H) { zero(h) }",
            null,
        },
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
        .{ src ++ "#[blaze::nopanic] fn f() { late() }", null },
        .{ src ++ "#[blaze::nopanic] fn f() { unsafe { late() } }", null },
        .{ src ++ "#[blaze::nopanic] fn f() { always() }", "needs_unsafe" },
        .{ src ++ "#[blaze::nopanic] fn f() { let g = late; g() }", null },
    };
    try each(.rust2015, &older);
    try each(.rust2021, &older);
    try each(.rust2024, &.{.{ src ++ "#[blaze::nopanic] fn f() { late() }", "needs_unsafe" }});
}

// The square of a number leaves 0 or 1 when divided by 4. That is true of every input, but the proof knows only
// that a mask of 3 gives at most 3.
const tried = "fn small(n: u32) -> u32 { let x = n & 255; (x * x) & 3 }";
const panicking =
    \\#[lang="panic"] fn failed(_: &'static str) -> ! { loop {} }
    \\
;

test "rust.contracts slot transfer requires a proved direction" {
    const caller =
        "#[blaze::nopanic] fn caller(i: usize, n: usize) -> usize { if i < n { resize(n) - i } else { 0 } }" ++
        panicking;
    try each(.blaze, &.{
        .{ caller ++ "#[blaze::ensures(|out| *out >= n)] fn resize(n: usize) -> usize { n }", null },
        .{ caller ++ "#[blaze::ensures(|out| n <= *out)] fn resize(n: usize) -> usize { n }", null },
        .{
            caller ++ "#[blaze::ensures(|out| *out >= n)] fn resize(n: usize) -> usize { 0 }",
            "arithmetic_may_overflow",
        },
        .{
            caller ++ "#[blaze::ensures(|out| *out <= n)] fn resize(n: usize) -> usize { 0 }",
            "arithmetic_may_overflow",
        },
    });
}

test "rust.contracts only a proved return bound removes caller arithmetic checks" {
    const caller = "#[blaze::nopanic] fn caller(n: u32) -> u32 { small(n) + 4294967294 }" ++ panicking;
    try each(.blaze, &.{
        .{ caller ++ "#[blaze::ensures(|out| *out < 2)] fn small(n: u32) -> u32 { n % 2 }", null },
        .{ caller ++ "#[blaze::ensures(|out| *out < 2)] fn small(n: u32) -> u32 { n }", "arithmetic_may_overflow" },
        .{ caller ++ tried, "arithmetic_may_overflow" },
        .{ caller ++ "#[blaze::ensures(|out| *out < 2)] " ++ tried, "arithmetic_may_overflow" },
    });
}

test "rust.contracts the proof of subscripts proves a condition, and its caller needs no guard" {
    const caller = "#[blaze::nopanic] fn caller(t: &[u8; 16], x: u64) -> u8 { t[low(x)] }" ++ panicking;
    const outside = "index_may_be_outside";
    try each(.blaze, &.{
        // A cast, a loop, and both parts of `&&`.
        .{ caller ++ "#[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { (x & 15) as usize }", null },
        .{
            caller ++
                "#[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { let mut n = 0usize; let mut y = x; while y != 0 && n < 15 { y = y / 16; n += 1; } n }",
            null,
        },
        .{
            caller ++
                "#[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { let mut n = 0usize; let mut y = x; while y != 0 && n < 16 { y = y / 16; n += 1; } n }",
            outside,
        },
        .{
            caller ++
                "#[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { let mut n = 0usize; let mut y = x; while y != 0 && n < 15 { y = y / 16; n += 2; } n }",
            outside,
        },
        .{
            caller ++
                "#[blaze::ensures(|out| *out >= 1 && *out < 16)] fn low(x: u64) -> usize { (x & 7) as usize + 1 }",
            null,
        },
        .{
            caller ++
                "#[blaze::requires(x < 16)] #[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { x as usize }",
            null,
        },
        // Either part of `||` may be the true one.
        .{
            caller ++ "#[blaze::ensures(|out| *out < 16 || *out < 99)] fn low(x: u64) -> usize { (x & 15) as usize }",
            outside,
        },
        .{ caller ++ "#[blaze::ensures(|out| *out < 17)] fn low(x: u64) -> usize { (x & 15) as usize }", outside },
        // Nobody says it, or it is not so.
        .{ caller ++ "fn low(x: u64) -> usize { (x & 15) as usize }", outside },
        .{ caller ++ "#[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { (x & 31) as usize }", outside },
        // A condition that can stop the program is not dropped.
        .{
            caller ++
                "#[blaze::ensures(|out| { let k = x + 1; k > 0 } && *out < 16)] fn low(x: u64) -> usize { (x & 15) as usize }",
            outside,
        },
        // The implementation at the call may be another.
        .{
            "#[blaze::nopanic] fn caller<L: Low>(t: &[u8; 16], x: u64) -> u8 { t[L::low(x)] } trait Low { #[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { (x & 15) as usize } }" ++ panicking,
            outside,
        },
        .{
            "struct Mask; impl Mask { #[blaze::ensures(|out| *out < 16)] fn low(x: u64) -> usize { (x & 15) as usize } } #[blaze::nopanic] fn caller(t: &[u8; 16], x: u64) -> u8 { t[Mask::low(x)] }" ++ panicking,
            null,
        },
    });
}

test "rust.contracts a value is proved at the exits that give one" {
    // What a caller has to see is that the check is gone, so the function must not panic.
    const types = panicking ++ "type Outcome<T, E> { #[lang=\"Ok\"] Good(T) | #[lang=\"Err\"] Bad(E) } ";
    try each(.blaze2027, &.{
        .{
            types ++
                "fn half(x: u32) -> u32 ! u8 never panic ensures result < 50 { if x == 0 { fail 1 } if x >= 100 { fail 2 } if x == 7 { return 49 } x / 2 }",
            null,
        },
        .{
            types ++ "fn half(x: u32) -> u32 ! u8 never panic ensures result < before(x) { if x < 2 { fail 1 } x / 2 }",
            null,
        },
    });
}

test "rust.contracts a range in a signature is proved where it can be" {
    const pct = panicking ++
        "fn pct(x: 0..100) -> 0..100 never panic { x } fn low(x: -5..5) -> i32 { x } type Outcome<T, E> { #[lang=\"Ok\"] Good(T) | #[lang=\"Err\"] Bad(E) } ";
    try each(.blaze2027, &.{
        // The caller knows the answer, and the function its parameter.
        .{ pct ++ "fn f(x: usize) -> usize never panic { if x < 100 { pct(x) + 1 } else { 0 } }", null },
        .{ pct ++ "fn f(x: 0..99) -> 0..100 never panic { x + 1 }", null },
        .{ pct ++ "fn f(xs: &[u8]) -> 0..100 ! u8 never panic { if xs.len() > 99 { fail 1 } xs.len() }", null },
    });
}

test "rust.contracts a value on entry takes part in a proof" {
    const caller = "fn caller(t: &[u8; 16], x: u64) -> u8 never panic { t[low(x)] }" ++ panicking;
    try each(.blaze2027, &.{
        .{ caller ++ "fn low(x: u64) -> usize ensures result < 16 && before(x) == x { (x & 15) as usize }", null },
        // What runs on entry may stop the program, so the condition keeps its check and says nothing to a caller.
        .{
            caller ++ "fn low(x: u64) -> usize ensures result < 16 && before(x + 1) > 0 { (x & 15) as usize }",
            "index_may_be_outside",
        },
    });
}

test "rust.contracts a condition on two values is proved from their order" {
    const head = panicking;
    const outside = "index_may_be_outside";
    const first =
        "#[blaze::nopanic] fn caller(s: &[u8], i: usize) -> u8 { let n = cut(s, i); if n > 0 { s[n - 1] } else { 0 } }";
    try each(.blaze, &.{
        .{
            head ++
                first ++
                "#[blaze::ensures(|out| *out <= s.len())] fn cut(s: &[u8], i: usize) -> usize { if i < s.len() { i } else { s.len() } }",
            null,
        },
        .{
            head ++
                first ++
                "#[blaze::ensures(|out| s.len() >= *out)] fn cut(s: &[u8], i: usize) -> usize { let mut k = 0; while k < s.len() && s[k] == 32 { k += 1; } k }",
            null,
        },
        .{
            head ++
                first ++
                "#[blaze::ensures(|out| *out <= s.len())] fn cut(s: &[u8], i: usize) -> usize { if i <= s.len() { i } else { i } }",
            outside,
        },
        .{ head ++ first ++ "fn cut(s: &[u8], i: usize) -> usize { if i < s.len() { i } else { s.len() } }", outside },
        // The length is that of the slice at the call, not of another one.
        .{
            head ++
                "#[blaze::nopanic] fn caller(s: &[u8], r: &[u8], i: usize) -> u8 { let n = cut(r, i); if n > 0 { s[n - 1] } else { 0 } } #[blaze::ensures(|out| *out <= s.len())] fn cut(s: &[u8], i: usize) -> usize { if i < s.len() { i } else { s.len() } }",
            outside,
        },
        .{
            head ++
                "#[blaze::nopanic] fn caller(s: &[u8], i: usize) -> u8 { let n = cut(s, i); if n > 0 { s[n - 1] } else { 0 } } #[blaze::ensures(|out| *out <= s.len())] fn cut(mut s: &[u8], i: usize) -> usize { let n = s.len(); s = &[]; n }",
            outside,
        },
    });
}

test "rust.ext_safe named lengths use the slice proof" {
    const pair =
        "#[lang=\"panic\"] fn failed(_: &'static str) -> ! { loop {} } fn pair(xs: [u8; n], ys: [u8; n]) -> usize { n } ";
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
