//! compiler/src/rust/flow/quoted-code.md
const std = @import("std");
const rust = @import("../mod.zig");
const programs = @import("programs.zig");
const fixture = rust.mono.closure_fixture;
const header = fixture[0..std.mem.indexOf(u8, fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for bool {}
    \\#[lang="drop"] trait Dispose {}
    \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\struct Row { size: i32, _extra: i32, r#type: i32, is_dir: bool }
    \\fn sample() -> Row { Row { size: 7, _extra: 5, r#type: 3, is_dir: false } }
    \\fn pick<F: FnOnce(Row) -> i32>(g: F) -> i32 { g(sample()) }
    \\struct One<T>(T);
    \\impl<T> One<T> {
    \\    fn map<F: FnOnce(T) -> i32>(self, g: F) -> i32 { g(self.0) }
    \\    fn r#where<F: FnOnce(T) -> bool>(self, g: F) -> i32 { if g(self.0) { 23 } else { 4 } }
    \\}
    \\enum Choice { None, Some(i32), Name, small }
    \\fn value(c: Choice) -> i32 {
    \\    match c { Choice::None => 2, Choice::Some(n) => n, Choice::Name => 6, Choice::small => 9 }
    \\}
    \\struct Point { a: i32 }
    \\impl Point { fn new(a: i32) -> Point { Point { a } } }
    \\fn read(p: Point) -> i32 { p.a }
    \\
;

const accepted = [_]struct { i32, []const u8 }{
    .{ 7, "fn f()->i32 { pick(.size) }" },
    .{ 1, "fn f()->i32 { pick(if .size > (._extra) { 1 } else { 0 }) }" },
    .{ 8, "struct Greek { δ: i32 } fn f()->i32 { One(Greek { δ: 8 }).map(.δ) }" },
    .{ 7, "fn f()->i32 { pick(|x| pick(.size)) }" },
    .{ 8, "fn f()->i32 { pick(._extra + .r#type) }" },
    .{ -7, "fn f()->i32 { pick(-.size) }" },
    .{ 11, "fn f()->i32 { pick(if !(.is_dir) { 11 } else { 2 }) }" },
    .{
        14,
        "trait Twice { fn twice(self)->i32; } impl Twice for i32 { fn twice(self)->i32 { self+self } } fn f()->i32 { pick(.size.twice()) }",
    },
    .{ 12, "fn f()->i32 { pick(.size + One(Point { a: 5 }).map(.a)) }" },
    .{ 7, "fn pass(n:i32)->i32 { n } fn f()->i32 { pass(pick(.size)) }" },
    .{ 18, "fn f()->i32 { let row = 11; pick(row + .size) }" },
    .{ 7, "macro_rules! select { ($($e:tt)*) => { pick($($e)*) } } fn f()->i32 { select!(.size) }" },
    .{ 7, "fn f()->i32 { One(sample()).map(.size) }" },
    .{ 23, "fn f()->i32 { One(sample()).where(!.is_dir) }" },
    .{ 4, "fn f()->i32 { One(sample()).where::<_>(.is_dir) }" },
    .{ 5, "fn f()->i32 { pick((.size, ._extra).1) }" },
    .{ 2, "fn f()->i32 { value(.None) }" },
    .{ 1, "fn f()->i32 { value(.Some(1)) }" },
    .{ 1, "fn f()->i32 { read(.new(1)) }" },
    .{ 1, "fn f()->i32 { read(.{ a: 1 }) }" },
    .{ 6, "fn f()->i32 { let x: Choice = .Name; value(x) }" },
    .{ 9, "fn f()->i32 { value({ let x: Choice = .small; x }) }" },
    .{ 9, "fn run<F: FnOnce(Row)->Choice>(g:F)->Choice { g(sample()) } fn f()->i32 { value(run(|x| .small)) }" },
    .{ 9, "struct Wrap { c: Choice } fn get(w: Wrap)->i32 { value(w.c) } fn f()->i32 { get(Wrap { c: .small }) }" },
};

test "rust.ext_row argument closures and omitted types run natively" {
    const host = @import("builtin");
    if (host.os.tag != .macos or host.cpu.arch != .aarch64) return error.SkipZigTest;
    var rows: programs.Rows = .{};
    for (accepted) |case| rows.check(programs.expectProgram(header, case[1], case[0]));
    try rows.end();
}

test "rust.ext_row a field argument to a non-callable parameter is a type mismatch" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var out: rust.mono.Product = .{};
    const source = header ++
        \\fn integer(n: i32) -> i32 { n }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { integer(.size) }
    ;
    const got = if (rust.compile.single(arena.allocator(), source, null, &out)) |_|
        "accepted"
    else |err|
        out.said.fault orelse @errorName(err);
    try std.testing.expectEqualStrings(
        "mismatched_types",
        got[0 .. std.mem.indexOfScalar(u8, got, ' ') orelse got.len],
    );
}
