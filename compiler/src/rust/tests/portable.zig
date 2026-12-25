//! What a program finds out about a crate below it does not depend on the program. `portable.Writer` makes bytes of it
//! that name nothing by a number of the program, so two programs that agree make the same file.
const std = @import("std");
const t = std.testing;
const compile = @import("../compile.zig");
const mono = @import("../mono/mod.zig");
const names = @import("../names/crate.zig");
const session = @import("../session.zig");
const portable = @import("../types/portable.zig");
const bodies = @import("../body/stored.zig");
const flows = @import("../flow/stored.zig");
const hasBody = @import("../check.zig").hasBody;
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const S = []const u8;
const debug = std.debug;

const library =
    \\#![feature(no_core,lang_items)] #![no_core]
    \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
    \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for usize {} impl Copy for bool {} impl<T:?Sized> Copy for &T {}
    \\#[lang="freeze"] pub unsafe auto trait Freeze {} #[lang="sync"] pub unsafe auto trait Sync {} pub unsafe auto trait Send {}
    \\#[lang="drop"] pub trait Drop { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T:?Sized>(_: &mut T) {}
    \\#[lang="tuple_trait"] pub trait Tuple {}
    \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
    \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
    \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; }
    \\#[lang="unsize"] pub trait Unsize<T: PointeeSized>: PointeeSized {} #[lang="coerce_unsized"] pub trait CoerceUnsized<T> {}
    \\impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\#[lang="panic_bounds_check"] fn failed(_: usize, _: usize) -> ! { loop {} }
    \\pub enum Option<T> { None, Some(T) } pub struct Cell<T>(pub T); impl<T> Drop for Cell<T> { fn drop(&mut self) {} }
;
const middle =
    \\#![no_core] use entry::*;
    \\pub unsafe auto trait Plain {}
    \\pub trait Shape { const SIDES: usize; type Of; fn area(&self) -> i32; fn twice(&self) -> i32 { let f = |x: i32| x; f(self.area()) } }
    \\pub trait Seen { fn seen(&self) -> i32; }
    \\pub struct Square<T> { pub side: i32, pub held: T } struct Pair { a: i32, b: Square<i32> }
    \\impl<T> Shape for Square<T> { const SIDES: usize = 4; type Of = T; fn area(&self) -> i32 { self.side } }
    \\impl Seen for Square<i32> { fn seen(&self) -> i32 { self.side } }
    \\const NAMES: &[(i32, &str); 2] = &[(1, "one"), (2, "two")];
    \\pub static TABLE: [i32; 3] = [7, 8, 9];
    \\pub fn object(s: &Square<i32>) -> &(dyn Seen + Plain + Send + Sync) { s }
    \\pub fn keeps<T>(x: T, b: bool) -> Option<Cell<T>> { let c = Cell(x); if b { return Option::None } Option::Some(c) }
    \\pub fn counts(n: usize) -> i32 { let mut i = 0; let r = &5; while true { match i { 0 => i = TABLE[n], 7 => { i = NAMES[1].0; } _ => break } } i = *r; i }
    \\pub fn calls<F: Fn(i32) -> i32>(f: F) -> i32 { let g = move |x: i32| f(x); g(3) }
    \\pub fn sides<S: Shape>(_: &S) -> usize { S::SIDES }
    \\pub fn nested(n: i32) -> usize { let _k = calls::<fn(i32) -> i32>; let _s = Square { side: n, held: Option::Some(n) }; sides(&_s) }
    \\const LEN: usize = 3; pub fn row(n: i32) -> [i32; LEN] { [n, n, n] }
    \\pub fn text() -> &'static str { const { NAMES[0].1 } }
;

pub const Program = struct {
    front: session.Session,
    db: session.Database,
    middle: *const names.Crate,
    keys: []portable.Key,

    /// `before` makes a crate that takes numbers between the library and `middle`.
    pub fn init(a: A, before: ?S, own: S) !*Program {
        const p = try a.create(Program);
        p.front = try .init(a, &.{});
        var none: mono.Product = .{};
        errdefer for (p.front.crates.items) |c| for (c.faults()) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
        const below = try compile.add(&p.front, library, &none, .rust2024, &.{});
        const entry: names.Dependency = .{ .name = "entry", .crate = below };
        if (before) |source| {
            _ = try compile.add(&p.front, source, &none, .rust2024, try a.dupe(names.Dependency, &.{entry}));
        }
        p.middle = try compile.add(&p.front, middle, &none, .rust2024, try a.dupe(names.Dependency, &.{entry}));
        _ = try compile.add(
            &p.front,
            own,
            &none,
            .rust2024,
            try a.dupe(names.Dependency, &.{ entry, .{ .name = "middle", .crate = p.middle } }),
        );
        p.db = try p.front.queries(1);
        p.keys = try a.alloc(portable.Key, p.front.crates.items.len);
        for (p.keys, 0..) |*key, i| key.* = @splat(@intCast(100 + i));
        p.keys[0] = @splat(1);
        p.keys[@backingInt(p.middle.options.id)] = @splat(2);
        return p;
    }

    /// Checks every second body of `middle`, from the first or the second on.
    pub fn check(p: *Program, a: A, half: u1) !void {
        var q = p.db.worker(a, 0);
        q.query_scratch = t.allocator;
        defer bodies.release(&q);
        try q.buildIndex();
        for (0..p.middle.rows.len) |i| {
            const d: Def = try .init(p.middle.options.id, @intCast(i));
            if (i % 2 == half and hasBody(p.middle, d, q.kind(d))) _ = try bodies.checked(&q, d);
        }
    }

    /// Everything about `middle`.
    pub fn file(p: *Program, a: A) ![]align(8) const u8 {
        var q = p.db.worker(a, 0);
        q.query_scratch = t.allocator;
        defer bodies.release(&q);
        errdefer for (q.faults.items) |f|
            debug.print("{t} {s} at {d}\n", .{ f.state, p.front.symbols.get(f.reason), f.def.index });
        try q.buildIndex();
        var w: portable.Writer = .{ .a = a, .ts = p.db.types, .text = p.front.symbols };
        var n: usize = 0;
        for (0..p.middle.rows.len) |i| {
            const d: Def = try .init(p.middle.options.id, @intCast(i));
            if (!hasBody(p.middle, d, q.kind(d))) continue;
            n += 1;
            switch ((try bodies.checked(&q, d)).*) {
                .body => |*b| try b.write(&w, a, @intCast(i)),
                .faults => |fs| {
                    for (fs) |f| debug.print("{t} {s} {s}\n", .{ f.code, f.left, f.right });
                    return error.Fault;
                },
                .refused => |r| return r.err,
            }
            for ([_]bool{ false, true }) |in_const| switch ((try flows.graph(&q, d, in_const)).*) {
                .family => |*f| try f.write(&w, a, @intCast(i), in_const),
                .fault => return error.GraphFault,
                .refused => |r| return r.err,
            };
        }
        errdefer debug.print("{d} bodies\n", .{n});
        try t.expect(n > 11);
        return w.finish(@splat(3), p.keys);
    }

    fn numbers(p: *const Program, a: A) !std.AutoHashMapUnmanaged(portable.Key, u11) {
        var out: std.AutoHashMapUnmanaged(portable.Key, u11) = .empty;
        for (p.keys, 0..) |key, i| try out.put(a, key, @intCast(i));
        return out;
    }
};

pub const plain =
    "#![no_core] use entry::*; use middle::*; pub fn f(n: i32) -> i32 { let s = Square { side: n, held: n }; s.twice() }";
pub const filler =
    "#![no_core] use entry::*; pub struct Other<T>(T); pub trait Far { fn far(&self) -> i32; } impl<T> Far for Other<T> { fn far(&self) -> i32 { 1 } } pub unsafe auto trait Early {} pub fn g(x: Other<(i32, usize)>) -> i32 { let c = |y: usize| x.far(); c(2) }";
const linear =
    "#![no_core] use entry::*; use middle::*; #[blaze::linear] struct Token(i32); fn end(t: Token) -> i32 { let Token(n) = t; n } pub fn f() -> i32 { end(Token(1)) }";

fn same(a: A, x: []align(8) const u8, y: []align(8) const u8) !void {
    _ = a;
    if (std.mem.eql(u8, x, y)) return;
    debug.print("{d} and {d} bytes, from {d} on\n", .{ x.len, y.len, std.mem.findDiff(u8, x, y).? });
    return error.OtherBytes;
}

test "rust.portable a crate has the same bodies in every program, whatever its number" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const one = try (try Program.init(a, null, plain)).file(a);
    const two = try (try Program.init(a, filler, plain)).file(a);
    try same(a, one, two);
}

test "rust.portable a type of the program that must be used up changes no body below it" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const with: *Program = try .init(a, null, linear);
    try t.expect(with.db.obligations);
    try same(a, try (try Program.init(a, null, plain)).file(a), try with.file(a));
}

test "rust.portable a type that names what the compiler made is refused each time" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p: *Program = try .init(a, null, plain);
    const Term = @import("../types/ty.zig").Term;
    const named = try p.db.types.make(.{ .fn_def = .{ .def = try .init(.made, 0), .args = .no_args } });
    var w: portable.Writer = .{ .a = a, .ts = p.db.types, .text = p.front.symbols };
    for (0..2) |_| {
        var b = w.bytes(a);
        try b.one(Term, &named);
        try t.expectEqual(error.GapMadeItem, w.failed.?);
        w.failed = null;
    }
    try t.expectEqual(0, w.term_ends.items.len);
}
