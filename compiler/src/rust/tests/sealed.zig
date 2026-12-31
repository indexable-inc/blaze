//! Access is decided by the edition of the definition and the place using it.
const std = @import("std");
const rust = @import("../mod.zig");
const t = std.testing;
const S = []const u8;
const spelled = @import("../syntax/spelled.zig").spelled;
const Edition = rust.ids.Edition;

const lang = "#![rustc_coherence_is_core] " ++ @import("programs.zig").items ++
    \\#[lang="copy"] pub trait Copy {}
    \\impl Copy for usize {}
    \\#[lang="drop"] pub trait Drop {}
    \\#[lang="freeze"] pub unsafe auto trait Freeze {}
    \\#[lang="unsafe_cell"] pub struct Cell<T>(pub T);
    \\impl<T> !Freeze for Cell<T> {}
    \\unsafe impl<T> Freeze for *const T {}
    \\
;

const Pair = struct {
    field: ?S = null,
    record: ?S = null,
    dep: S,
    from: Edition = .blaze2027,
    to: Edition = .blaze2027,
    depth: rust.check.Depth = .types,
    /// What the flow graph of `src` breaks, where its types are right.
    flow: ?@import("../flow/fault.zig").Code = null,

    fn check(pair: Pair, src: S, want: ?rust.typed.Code, method: ?S) !void {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var session = try rust.session.Session.init(a, &.{});
        var product: rust.mono.Product = .{};
        const dep_src = try spelled(a, pair.from, try std.mem.concat(a, u8, &.{ lang, pair.dep }));
        const dep = rust.compile.add(&session, dep_src, &product, pair.from, &.{}) catch |err| {
            std.debug.print("dependency {t} {?s}\n{s}\n", .{ pair.from, product.said.fault, dep_src });
            return err;
        };
        errdefer std.debug.print("{t} -> {t} {s} {?s}\n", .{ pair.from, pair.to, src, product.said.fault });
        const root = try rust.compile.add(&session, src, &product, pair.to, &.{.{ .name = "dep", .crate = dep }});
        var db = try session.queries(1);
        const report = try rust.check.program(
            a,
            t.allocator,
            &db,
            &.{ .{ .crate = dep }, .{ .crate = root } },
            .{},
            null,
            pair.depth,
            null,
        );
        errdefer for (report.faults) |f| std.debug.print("{s} {s}\n", .{ f.reason, f.left });
        if (pair.flow) |code| {
            for (report.faults) |f| if (f.cause == .flow and f.cause.flow == code) return;
            return error.MissingDiagnostic;
        }
        const code = want orelse return t.expectEqual(0, report.status());
        for (report.faults) |f| {
            if (f.cause != .typed or f.cause.typed != code) continue;
            try t.expect(f.certain);
            if (pair.field) |field| try t.expectEqualStrings(field, f.field);
            if (pair.record) |name| try t.expect(std.mem.indexOf(u8, f.record_hint, name) != null);
            if (method) |name| try t.expect(std.mem.indexOf(u8, f.left, name) != null);
            return;
        }
        return error.MissingDiagnostic;
    }
};

test "rust.ext_named field errors identify the expected struct across crates" {
    var pair: Pair = .{
        .dep = "pub type Window(pub width: usize, pub height: usize)",
        .record = "Window",
        .field = "widht",
    };
    try pair.check("fn f() -> dep::Window { (widht: 1, height: 2) }", .not_a_struct_field, null);
    pair.field = "width";
    try pair.check("fn f() -> dep::Window { (height: 2) }", .missing_field, null);
    try pair.check("fn f() -> dep::Window { (width: false, height: 2) }", .mismatched_types, null);
    pair.from = .rust2021;
    pair.dep = "pub struct Window { width: usize, pub height: usize }";
    try pair.check("fn f() -> dep::Window { (width: 1, height: 2) }", .private_member, null);
}

test "rust.ext_named an older caller of a function with named lengths leaves the test to it" {
    var pair: Pair = .{
        .dep = "impl<T> [T] { #[lang=\"slice_len_fn\"] pub fn len(self) -> usize { 0 } } #[lang=\"panic\"] fn failed(_: *const u8) -> ! { loop {} } pub fn pair(xs: [usize; n], ys: [usize; n]) -> usize { n }",
        .depth = .flow,
        .flow = .length_mismatch,
    };
    try pair.check("fn f(xs: [usize; 4], ys: [usize; 3]) -> usize { dep::pair(xs, ys) }", null, null);
    pair.flow = null;
    // Its own subscript is what the proof is for.
    pair.to = .rust2024;
    try pair.check(
        "pub fn f(i: usize) -> usize { let _n = dep::pair(&[1, 2, 3, 4], &[1, 2, 3]); [5, 6][i] }",
        null,
        null,
    );
}

const open =
    \\mod inner {
    \\    pub(crate) struct User { pub(self) age: usize }
    \\    impl User { const AGE: usize = 3; fn age(self) -> usize { self.age } }
    \\    const ZERO: usize = 0;
    \\}
    \\pub use inner::User as Export;
    \\use inner::User as Local;
;

test "rust.sealed open items and explicit reexports work from both editions" {
    for ([_]Edition{ .blaze2027, .rust2021 }) |to| {
        const pair: Pair = .{ .dep = open, .to = to };
        try pair.check(
            \\fn f() -> usize {
            \\    let mut user = dep::inner::User { age: dep::inner::ZERO };
            \\    user.age = dep::Export::AGE;
            \\    user.age()
            \\}
        , null, null);
        try t.expectError(error.NameFault, pair.check("use dep::Local;", null, null));
    }
}

const buffer =
    \\type Data(usize)
    \\impl Data { fn reset(mut self) { self.0 = 0; } fn get(self) -> usize { self.0 } }
    \\sealed type Buffer(data: Data, pub len: usize)
    \\impl Buffer {
    \\    fn clear(mut self) { self.len = 0; }
    \\    fn reset_data(mut self) { self.data.reset(); }
    \\    fn new() -> Self { Self { data: Data(0), len: 0 } }
    \\}
    \\mod child { fn change(mut b: super::Buffer) { b.len = 1; } }
;
const start = "use dep::{Buffer,Data}; fn f() { let mut buf = Buffer::new(); ";

test "rust.sealed reads, borrows and patterns preserve the owner's control of a field" {
    const pair: Pair = .{ .dep = buffer };
    try pair.check(
        start ++ "let _n = buf.len; let _d = &buf.data; let Buffer { len, .. } = buf; buf.clear(); }",
        null,
        null,
    );
    try pair.check(start ++ "buf.len = 1; }", .sealed_field, "clear");
    try pair.check(start ++ "let _n = buf.data.0; let _m = buf.data.get(); }", null, null);
    try pair.check(start ++ "buf.data.0 = 1; }", .sealed_field, "reset_data");
    try pair.check(start ++ "buf.data.reset(); }", .sealed_field, "reset_data");
    inline for (.{
        "let _n = &mut buf.len;",
        "let _d = buf.data;",
        "let _b = Buffer { data: Data(0), len: 0 };",
        "let _b = Buffer { len: 1, ..buf };",
        "let _b = Buffer { ..buf };",
        "match mut buf { Buffer { len, .. } => len = 1 }",
        "match move buf { Buffer { data, .. } => { let _d = data; } }",
        "mem::take(&mut buf.data);",
    }) |body| {
        try pair.check(
            start ++ body ++ "} mod mem { pub fn take<T>(_: &mut T) -> T { loop {} } }",
            .sealed_field,
            null,
        );
    }
    try (Pair{ .dep = buffer, .to = .rust2021 }).check(start ++ "let _n = buf.len; }", .private, null);
}

test "rust.sealed nested interior mutation stops a look, a pointer stops the search" {
    const pair: Pair = .{ .dep = "type Inner(Cell<usize>) sealed type Outer(cell: Inner, ptr: *const Inner)" };
    try pair.check("fn f(x: dep::Outer) { let _p = &x.ptr; }", null, null);
    try pair.check("fn f(x: dep::Outer) { let _c = &x.cell; }", .sealed_field, null);
    try pair.check("fn f(x: dep::Outer) { let dep::Outer { cell, .. } = x; }", .sealed_field, null);
}

test "rust.sealed a sibling in the same crate can read but cannot change" {
    const pair: Pair = .{ .dep = "" };
    const same = "mod store { sealed type Count(n: usize) } mod other { fn f(mut x: crate::store::Count) { ";
    try pair.check(same ++ "let _n = x.n; } }", null, null);
    try pair.check(same ++ "x.n = 2; } }", .sealed_field, null);
}

test "rust.sealed tuple and union construction, contextual word and field mark" {
    const pair: Pair = .{ .dep = "sealed type Id(usize) sealed union Bits { n: usize }" };
    try pair.check("type Flags(sealed: usize) fn sealed(sealed: dep::Id) -> usize { sealed.0 }", null, null);
    try pair.check("type Choice { One(usize) } fn f() { let Choice::One(n) = Choice::One(1); }", null, null);
    try pair.check("fn f() { let _i = dep::Id(0); }", .sealed_field, null);
    try pair.check("fn f() { let _u = dep::Bits { n: 1 }; }", .sealed_field, null);
    try t.expectError(error.NameFault, pair.check("type Bad(sealed n: usize)", null, null));
    try t.expectError(error.NameFault, pair.check("sealed type E { A }", null, null));
    try t.expectError(error.NameFault, (Pair{ .dep = "", .to = .rust2021 }).check("sealed struct Bad;", null, null));
}

test "rust.sealed Rust 2021 field privacy survives macro expansion at either call site" {
    const old =
        \\pub struct X { hidden: usize, pub shown: usize }
        \\#[macro_export] macro_rules! hidden { ($x:ident) => { $x.hidden } }
    ;
    for ([_]Edition{ .rust2021, .blaze2027 }) |to| {
        const pair: Pair = .{ .dep = old, .from = .rust2021, .to = to };
        try pair.check("fn f(x: dep::X) -> usize { x.shown }", null, null);
        try pair.check("fn f(x: dep::X) -> usize { x.hidden }", .private, null);
        const call = "fn f(x: dep::X) -> usize { dep::hidden!(x) }";
        // Blaze 2027 refuses the call before it expands.
        if (to == .rust2021) {
            try pair.check(call, .private, null);
        } else {
            try t.expectError(error.NameFault, pair.check(call, null, null));
        }
    }
}

test "rust.sealed a tuple constructor stays protected through an alias" {
    const dep = "mod m { sealed type Id(usize) } pub use m::Id as Key;";
    const pair: Pair = .{ .dep = dep };
    try pair.check("use dep::Key; fn number(x: Key) -> usize { let Key(n) = x; n }", null, null);
    try pair.check("use dep::Key; fn f() { let _make = Key; }", .sealed_field, null);
    const rust_user: Pair = .{ .dep = dep, .to = .rust2021 };
    try rust_user.check("use dep::Key; fn keep(x: Key) -> Key { x }", null, null);
    try t.expectError(error.NameFault, rust_user.check("use dep::Key; fn f() { let _id = Key(1); }", null, null));
}

test "rust.sealed a Rust module keeps its private names and restricted exports" {
    const dep = "mod inner { pub struct X { pub n: usize } } pub use inner::X; pub(crate) const N: usize = 1;";
    for ([_]Edition{ .rust2021, .blaze2027 }) |to| {
        const pair: Pair = .{ .dep = dep, .from = .rust2021, .to = to };
        try pair.check("fn f() -> dep::X { dep::X { n: 0 } }", null, null);
        try t.expectError(error.NameFault, pair.check("use dep::inner::X;", null, null));
        try t.expectError(error.NameFault, pair.check("use dep::N;", null, null));
    }
}

const labels =
    \\#[blaze::given(marker)] pub trait Label {}
    \\impl Label for usize {}
    \\pub struct Item<T>(pub T);
    \\pub enum Event<T> { Ready, Data(Item<T>) }
    \\
;

test "rust.sealed given bounds follow the defining edition and every variant" {
    const need = "fn need<T: dep::Label>() {} ";
    const good = need ++ "fn f() { need::<dep::Event<usize>>(); }";
    const pair: Pair = .{ .dep = labels, .to = .rust2021 };
    try pair.check(good, null, null);
    try pair.check(need ++ "fn f() { need::<dep::Event<u8>>(); }", .unsatisfied_bound, null);
    const frozen: Pair = .{ .dep = labels, .from = .rust2021 };
    try frozen.check(good, .unsatisfied_bound, null);
}

test "rust.sealed a written impl survives sealing and an opt-out" {
    const pair: Pair = .{ .dep = labels ++
        \\sealed type Secret(usize)
        \\#[blaze::no(Label)] type Hidden(usize)
        \\#[blaze::no(Label)] sealed type Written(u8)
        \\impl Label for Written {}
    };
    const need = "fn need<T: dep::Label>() {} fn f() { need::<dep::";
    try pair.check(need ++ "Written>(); }", null, null);
    try pair.check(need ++ "Secret>(); }", .unsatisfied_bound, null);
    try pair.check(need ++ "Hidden>(); }", .unsatisfied_bound, null);
}

test "rust.sealed duplication excludes resources even when their fields can duplicate" {
    const pair: Pair = .{ .dep =
        \\#[blaze::given(duplicate)] trait Duplicate { fn dup(self) -> Self; }
        \\impl Duplicate for usize { fn dup(self) -> Self { self } }
        \\impl Copy for *const usize {}
        \\impl Duplicate for *const usize { fn dup(self) -> Self { self } }
        \\type Value(usize)
        \\type Address(*const usize)
        \\#[blaze::linear] type Ticket(usize)
        \\type Guard(usize)
        \\impl Drop for Guard {}
    };
    const need = "fn need<T: dep::Duplicate>() {} fn f() { need::<dep::";
    try pair.check(need ++ "Value>(); }", null, null);
    try pair.check(need ++ "Address>(); }", .unsatisfied_bound, null);
    try pair.check(need ++ "Ticket>(); }", .unsatisfied_bound, null);
    try pair.check(need ++ "Guard>(); }", .unsatisfied_bound, null);
}

test "rust.sealed a failed written condition cannot be bypassed by fields" {
    const pair: Pair = .{ .dep = labels ++
        \\trait Allowed {}
        \\type Restricted<T>(T)
        \\impl<T: Allowed> Label for Restricted<T> {}
    };
    try pair.check(
        "fn need<T: dep::Label>() {} fn f() { need::<dep::Restricted<usize>>(); }",
        .unsatisfied_bound,
        null,
    );
}

test "rust.sealed a recursive field does not hide a missing sibling bound" {
    const pair: Pair = .{ .dep = labels ++
        \\type Link<T>(*const T)
        \\impl<T: Label> Label for Link<T> {}
        \\type Good(next: Link<Good>, value: usize)
        \\type Bad(next: Link<Bad>, missing: u8)
        \\type Outer(inner: Bad)
    , .field = "missing" };
    const need = "fn need<T: dep::Label>() {} ";
    try pair.check(need ++ "fn f() { need::<dep::Good>(); }", null, null);
    try pair.check(need ++ "fn f() { need::<dep::Outer>(); }", .unsatisfied_bound, null);
}

test "rust.sealed a missing method names the field that lacks its trait" {
    const pair: Pair = .{ .dep =
        \\#[blaze::given(duplicate)] trait Duplicate { fn dup(self) -> Self; }
        \\type Record(file: u8)
    , .field = "file" };
    try pair.check("use dep::Duplicate; fn f(x: dep::Record) { let y = x.dup(); }", .unsatisfied_bound, null);
}
