const std = @import("std");
const rust = @import("../mod.zig");
const mono = rust.mono;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const unsatisfied_bound = "unsatisfied_bound";

const header = mono.reduced[0..mem.indexOf(u8, mono.reduced, "#[lang=\"freeze\"]").?] ++
    \\#[lang="freeze"] pub unsafe auto trait Frozen {}
    \\#[lang="drop"] trait D { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="phantom_data"] struct Owns<T>;
    \\#[lang="add"] trait Add<R = Self> { type Output; fn add(self, r: R) -> Self::Output; }
    \\#[lang="eq"] trait Same<R = Self> { fn eq(&self, r: &R) -> bool; fn ne(&self, r: &R) -> bool; }
    \\#[lang="add_assign"] trait AddTo<R = Self> { fn add_assign(&mut self, r: R); }
    \\#[lang="blaze_struct"] trait Struct {}
    \\#[lang="blaze_fields"] struct Fields<T, P = ()> { t: Owns<T>, p: Owns<P> }
    \\#[lang="field_representing_type"] struct Key<T, const V: u32, const I: u32> { t: Owns<T> }
    \\impl<T, const V: u32, const I: u32> Duplicable for Key<T, V, I> {}
    \\#[lang="blaze_field"] trait Field<Base> { type Type; }
    \\fn fields_of<T: Struct>() -> Fields<T> { Fields { t: Owns, p: Owns } }
    \\fn all<T: Struct>(_x: &T) -> Fields<T> { fields_of::<T>() }
    \\#[lang="deref"] trait Deref { #[lang="deref_target"] type Target: ?Sized; fn deref(&self) -> &Self::Target; }
    \\#[lang="discriminant_kind"] trait Tagged { #[lang="discriminant_type"] type Tag; }
    \\#[lang="blaze_enum"] trait Enum {}
    \\#[lang="blaze_unit_enum"] trait UnitEnum: Enum {}
    \\#[lang="blaze_variants"] struct Variants<T> { t: Owns<T> }
    \\#[lang="blaze_variant_representing_type"] struct Which<T, const V: u32> { t: Owns<T> }
    \\#[lang="blaze_variant_of"] #[repr(transparent)] struct View<T, const V: u32> { value: T }
    \\impl<T, const V: u32> Duplicable for Which<T, V> {}
    \\#[rustc_intrinsic] fn discriminant_value<T>(v: &T) -> <T as Tagged>::Tag;
    \\#[rustc_intrinsic] const fn blaze_variant_index<V>() -> usize;
    \\#[rustc_intrinsic] const fn blaze_variant_discriminant<V, E>() -> <E as Tagged>::Tag;
    \\#[rustc_intrinsic] unsafe(transmute) fn transmute_unchecked<A, B>(a: A) -> B;
    \\enum Maybe<T> { No, Yes(T) }
    \\#[lang="blaze_variant"] trait Variant<Base: Enum>: Sized + Duplicable {
    \\  type View: Struct;
    \\  const INDEX: usize = blaze_variant_index::<Self>();
    \\  const TAG: <Base as Tagged>::Tag = blaze_variant_discriminant::<Self, Base>();
    \\  fn index(self) -> usize { Self::INDEX }
    \\  fn fields(self) -> Fields<Self::View> { fields_of::<Self::View>() }
    \\  fn of(self, v: &Base) -> Maybe<&Self::View> { if unsafe(transmute) { transmute_unchecked::<<Base as Tagged>::Tag, isize>(discriminant_value(v)) == transmute_unchecked::<<Base as Tagged>::Tag, isize>(Self::TAG) } { Maybe::Yes(unsafe(ptr) { &*(v as *const Base as *const Self::View) }) } else { Maybe::No } }
    \\}
    \\fn variants_of<T: Enum>() -> Variants<T> { Variants { t: Owns } }
    \\pub enum Shape { Dot, Line(i32), Box { w: i32, solid: bool } }
    \\trait Weigh { fn weigh(&self) -> i32; }
    \\impl Weigh for i32 { fn weigh(&self) -> i32 { *self } }
    \\impl Weigh for bool { fn weigh(&self) -> i32 { if *self { 100 } else { 0 } } }
    \\impl<T: Weigh> Weigh for &T { fn weigh(&self) -> i32 { (**self).weigh() } }
    \\pub struct P { pub a: i32, pub b: bool }
    \\impl Weigh for P { fn weigh(&self) -> i32 { 1000 } }
    \\pub struct N { pub x: i64, pub y: u64, pub z: i64 }
    \\impl Weigh for i64 { fn weigh(&self) -> i32 { *self as i32 } }
    \\impl Weigh for u64 { fn weigh(&self) -> i32 { *self as i32 * 10 } }
    \\pub struct G<T> { pub x: T, pub y: i32 }
    \\pub struct U {}
    \\pub struct Mute(pub i32);
    \\pub struct M { pub loud: i32, pub mute: Mute }
    \\struct Hidden { a: i32 }
    \\#[blaze::reflect] struct Shown { a: i32 }
    \\fn p() -> P { P { a: 3, b: true } }
    \\
;
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";

const active_fields =
    \\fn score<E: Enum>(value: &E) -> i32 {
    \\    let mut n = 0;
    \\    inline for arm in value {
    \\        n += arm.index as i32;
    \\        let payload = arm.payload;
    \\        inline for field in payload { n += field.weigh(); }
    \\        inline for field in payload { n += Weigh::weigh(field); }
    \\    }
    \\    n
    \\}
;

const Case = struct { i32, []const u8, []const u8 };
/// Result, items, body of `main`.
const accepted = [_]Case{
    .{
        100,
        "fn bytes(s: &'static str) -> &'static [u8] { unsafe(ptr) { &*(s as *const str as *const [u8]) } } fn named<E: Enum>(x: &E) -> i32 { inline for arm in x { let fields = arm.payload; inline for f in fields { if let [b's',b'o',b'l',b'i',b'd'] = bytes(f.name) { return f.weigh(); } } } 0 }",
        "named(&Shape::Box { w: 3, solid: true })",
    },
    .{ 229, active_fields, "score(&Shape::Dot) + score(&Shape::Line(5)) + score(&Shape::Box { w: 8, solid: true })" },
    // Fields of different types, each with its own impl.
    .{ 103, "", "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { n += p.[f].weigh(); } n" },
    // The domain can come from a value, and the binding can be ignored.
    .{ 2, "", "let p = p(); let mut n = 0; inline for _ in all(&p) { n += 1; } n" },
    // No fields, no iterations.
    .{ 0, "", "let mut n = 0; inline for _ in fields_of::<U>() { n += 1; } n" },
    // `break` leaves the loop, `continue` ends one iteration, labels reach both.
    .{ 1, "", "let mut n = 0; inline for _ in fields_of::<P>() { n += 1; break; } n" },
    .{ 0, "", "let mut n = 0; inline for _ in fields_of::<P>() { if true { continue; } n += 1; } n" },
    .{ 2, "", "let mut n = 0; 'a: inline for _ in fields_of::<P>() { loop { n += 1; continue 'a; } } n" },
    .{ 1, "", "let mut n = 0; 'a: inline for _ in fields_of::<P>() { loop { n += 1; break 'a; } } n" },
    .{
        3,
        "fn first(p: &P) -> i32 { inline for f in fields_of::<P>() { return p.[f].weigh(); } 9 }",
        "let p = p(); first(&p)",
    },
    // Reading and writing through a reference.
    .{
        103,
        "fn sum(p: &P) -> i32 { let mut n = 0; inline for f in all(p) { n += p.[f].weigh(); } n }",
        "let p = p(); sum(&p)",
    },
    .{
        3,
        "trait Set { fn set(&mut self); } impl Set for i32 { fn set(&mut self) { *self = 3; } } impl Set for bool { fn set(&mut self) { *self = false; } }",
        "let mut p = p(); inline for f in fields_of::<P>() { p.[f].set(); } let mut n = 0; inline for f in fields_of::<P>() { n += p.[f].weigh(); } n",
    },
    // A binding inside the body has another type in each copy.
    .{ 103, "", "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { let v = &p.[f]; n += v.weigh(); } n" },
    .{
        103,
        "fn id<T>(t: &T) -> &T { t }",
        "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { n += id(&p.[f]).weigh(); } n",
    },
    // A call in the body takes its hidden argument in every copy.
    .{
        107,
        "struct Log(i32); fn add(n: i32) -> i32 using log: &Log { n + log.0 }",
        "let p = p(); let mut n = 0; with log = Log(2) { inline for f in fields_of::<P>() { n += add(p.[f].weigh()); } } n",
    },
    // Each instance of a generic owner unrolls with its own arguments.
    .{
        103,
        "fn pick<const K: i32>(p: &P) -> i32 { let mut n = 0; inline for f in fields_of::<P>() { n += p.[f].weigh(); } n }",
        "let p = p(); pick::<1>(&p)",
    },
    // A loop in the body of a loop.
    .{ 6, "", "let mut n = 0; inline for _ in fields_of::<P>() { inline for _ in fields_of::<N>() { n += 1; } } n" },
    .{
        5,
        "",
        "let mut n = 0; inline for _ in fields_of::<P>() { n += 1; } inline for _ in fields_of::<N>() { n += 1; } n",
    },
    // Wider than two registers, and both fields of an outer and an inner loop.
    .{
        24,
        "",
        "let v = N { x: 1, y: 2, z: 3 }; let mut n = 0; inline for f in fields_of::<N>() { n += v.[f].weigh(); } n",
    },
    .{
        333,
        "",
        "let p = p(); let v = N { x: 1, y: 1, z: 1 }; let mut n = 0; inline for f in fields_of::<P>() { inline for g in fields_of::<N>() { n += p.[f].weigh() + v.[g].weigh(); } } n",
    },
    .{ 7, "", "let t = (3, 4); let mut n = 0; inline for f in fields_of::<(i32, i32)>() { n += t.[f].weigh(); } n" },
    // An associated type of the member stays opaque, and still has its bounds.
    .{
        4,
        "trait Next { type Out: Weigh; fn next(&self) -> Self::Out; } impl Next for i32 { type Out = i32; fn next(&self) -> i32 { *self + 1 } } impl Next for bool { type Out = i32; fn next(&self) -> i32 { 0 } }",
        "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { n += p.[f].next().weigh(); } n",
    },
    // `match`, tuples and moves in the body.
    .{
        206,
        "",
        "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { let t = (p.[f].weigh(), 2); match t { (a, 2) => n += a * 2, _ => return 0 } } n",
    },
    // The inner domain is the outer member, so each copy unrolls differently.
    .{
        126,
        "pub struct Two { pub p: P, pub t: (i32, i32, i32) }",
        "let v = Two { p: p(), t: (5, 8, 10) }; let mut n = 0; inline for f in fields_of::<Two>() { inline for g in all(&v.[f]) { n += v.[f].[g].weigh(); } } n",
    },
    // Arguments of the container and of the owner.
    .{
        107,
        "",
        "let v = G { x: true, y: 7 }; let mut n = 0; inline for f in fields_of::<G<bool>>() { n += v.[f].weigh(); } n",
    },
    .{
        14,
        "fn twice<T: Weigh>(t: &T, p: &(i32, i32)) -> i32 { let mut n = 0; inline for f in all(p) { n += t.weigh() + p.[f].weigh(); } n }",
        "twice(&3, &(4, 4))",
    },
    // Each variant, its place, and the fields of the one a value has.
    .{ 3, "", "let mut n = 0; inline for _ in variants_of::<Shape>() { n += 1; } n" },
    .{ 3, "", "let mut n = 0usize; inline for v in variants_of::<Shape>() { n += v.index(); } n as i32" },
    .{ 3, "", "let mut n = 0; inline for v in variants_of::<Shape>() { inline for _ in v.fields() { n += 1; } } n" },
    .{
        1,
        "",
        "let s = Shape::Line(4); let mut n = 0; inline for v in variants_of::<Shape>() { match v.of(&s) { Maybe::Yes(_) => n += v.index() as i32, Maybe::No => {} } } n",
    },
    .{
        1405,
        "fn all_fields(s: &Shape) -> i32 { let mut n = 0; inline for v in variants_of::<Shape>() { if let Maybe::Yes(x) = v.of(s) { inline for f in v.fields() { n += x.[f].weigh(); } } } n }",
        "all_fields(&Shape::Dot) + all_fields(&Shape::Line(5)) + 13 * all_fields(&Shape::Box { w: 0, solid: true }) + all_fields(&Shape::Box { w: 0, solid: true })",
    },
    .{
        7,
        "pub enum One<T> { Only(T, i32) }",
        "let s = One::Only(3, 4); let mut n = 0; inline for v in variants_of::<One<i32>>() { if let Maybe::Yes(x) = v.of(&s) { inline for f in v.fields() { n += x.[f].weigh(); } } } n",
    },
    // The mark opens private fields to the loop.
    .{ 1, "", "let mut n = 0; inline for _ in fields_of::<Shown>() { n += 1; } n" },
};

const Refused = struct { []const u8, []const u8, []const u8, []const u8 };
/// Fault or error, items, body of `main`, name of the field.
const refused = [_]Refused{
    .{
        "bound",
        active_fields ++ " pub enum Mixed { Good(i32), Bad { silent: Mute } }",
        "score(&Mixed::Good(1))",
        "silent",
    },
    .{ "no_field", "", "inline for v in variants::<Shape>() { let p = v.payload; } 0", "" },
    .{ "GapMemberPayloadUse", "fn take<T>(x: T) {}", "inline for arm in &Shape::Dot { take(arm.payload); } 0", "" },
    .{ "GapMutableMemberLoop", "", "let mut x = Shape::Dot; inline for a in &mut x {} 0", "" },
    .{ "not_iterable", "", "inline for a in &p() {} 0", "" },
    .{
        unsatisfied_bound,
        "fn weigh<T: Weigh>(t: &T) -> i32 { t.weigh() }",
        "let m = M { loud: 1, mute: Mute(2) }; let mut n = 0; inline for f in fields_of::<M>() { n += weigh(&m.[f]); } n",
        "mute",
    },
    .{
        "no_method",
        "",
        "let m = M { loud: 1, mute: Mute(2) }; let mut n = 0; inline for f in fields_of::<M>() { n += m.[f].weigh(); } n",
        "mute",
    },
    // Only `Weigh` was asked for, so the body may not assume `i32`.
    .{ "mismatched_types", "", "let p = p(); let mut n = 0; inline for f in fields_of::<P>() { n = p.[f]; } n", "" },
    .{ unsatisfied_bound, "", "inline for _ in fields_of::<Hidden>() {} 0", "" },
    .{ unsatisfied_bound, "", "inline for _ in fields_of::<i32>() {} 0", "" },
    .{ "private", "", "inline for _ in (Fields::<Hidden> { t: Owns, p: Owns }) {} 0", "" },
    .{ "not_iterable", "", "inline for _ in p() {} 0", "" },
    .{ "no_field", "", "let p = p(); let i = 0; p.[i]; 0", "" },
    .{ "mismatched_types", "", "let u = U {}; inline for f in fields_of::<P>() { u.[f]; } 0", "" },
    .{ "type_annotations_needed", "", "inline for _ in fields_of() {} 0", "" },
    // A value of one member's type cannot outlive its iteration.
    .{ "member_escapes", "", "let p = p(); let v; inline for f in fields_of::<P>() { v = &p.[f]; } 0", "" },
    .{
        unsatisfied_bound,
        "pub struct Two { pub p: P, pub n: i32 }",
        "let v = Two { p: p(), n: 1 }; inline for f in fields_of::<Two>() { inline for g in all(&v.[f]) {} } 0",
        "n",
    },
    .{
        unsatisfied_bound,
        "",
        "let t = (1, Mute(2)); let mut n = 0; inline for f in all(&t) { n += t.[f].weigh(); } n",
        "1",
    },
    .{
        "no_method",
        "pub enum E { A(i32), B { mute: Mute } }",
        "let e = E::A(1); let mut n = 0; inline for v in variants_of::<E>() { if let Maybe::Yes(x) = v.of(&e) { inline for f in v.fields() { n += x.[f].weigh(); } } } n",
        "mute",
    },
    .{ unsatisfied_bound, "", "inline for _ in variants_of::<P>() {} 0", "" },
    .{ "no_field", "", "let s = Shape::Dot; inline for v in variants_of::<Shape>() { s.[v]; } 0", "" },
    .{
        "GapExplicitDiscriminant",
        "pub enum E { A = 4 }",
        "let e = E::A; let mut n = 0; inline for v in variants_of::<E>() { if let Maybe::Yes(_) = v.of(&e) { n += 1; } } n",
        "",
    },
    // Found in one copy only, by ownership.
    .{
        "moved",
        "struct Own<T>(T); pub struct W { pub a: i32, pub b: Mute } fn eat<T>(_t: T) {}",
        "let w = W { a: 1, b: Mute(2) }; inline for f in fields_of::<W>() { eat(w.[f]); eat(w.[f]); } 0",
        "b",
    },
    .{ "GapMemberCapture", "", "let p = p(); inline for f in fields_of::<P>() { let g = || { p.[f]; }; } 0", "" },
    .{ "GapGenericMembers", "fn g<T: Struct>() { inline for _ in fields_of::<T>() {} }", "g::<P>(); 0", "" },
};

fn source(a: mem.Allocator, items: []const u8, main: []const u8) ![]const u8 {
    return mem.concat(a, u8, &.{ header, items, "\n", entry, "{ ", main, " }" });
}

test "rust.ext_comptime finite binders require Blaze and suggest the missing premise" {
    const items = "fn need<T>() where for<K: Field<T>> K::Type: Weigh {} fn pass<T>() { need::<T>(); }";
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = try source(a, items, "pass::<P>(); 0");
    var out: mono.Product = .{};
    if (rust.compile.singleEdition(a, src, null, &out, .blaze)) |_| return error.TestUnexpectedResult else |_| {
        try testing.expect(mem.indexOf(u8, out.said.fault orelse "", "add `where each T: Weigh`") != null);
    }
    var other: mono.Product = .{};
    const gated = try mem.concat(a, u8, &.{ "#![feature(blaze_comptime)]\n", src });
    if (rust.compile.singleEdition(a, gated, null, &other, .rust2024)) |_| return error.TestUnexpectedResult else |_| {
        try testing.expectEqualStrings("gap", other.said.fault orelse "");
    }
}

// Reduced Debug writes the last three formatted values, in order.
const print_fields =
    \\struct Output(&'static str, &'static str, &'static str);
    \\impl Output {
    \\    fn push(&mut self, text: &'static str) {
    \\        self.0 = self.1;
    \\        self.1 = self.2;
    \\        self.2 = text;
    \\    }
    \\}
    \\trait Debug { fn fmt(&self, out: &mut Output); }
    \\impl Debug for bool { fn fmt(&self, out: &mut Output) { out.push(if *self { "true" } else { "false" }); } }
    \\impl Debug for i32 { fn fmt(&self, out: &mut Output) { out.push(if *self == 3 { "3" } else { "?" }); } }
    \\impl Debug for u8 { fn fmt(&self, out: &mut Output) { out.push(if *self == 7 { "7" } else { "?" }); } }
    \\impl Debug for (i32, bool) { fn fmt(&self, out: &mut Output) { print(self, out); } }
    \\fn print<T: Struct>(values: &T, out: &mut Output) where for<F: Field<T>> F::Type: Debug {
    \\    inline for f in fields_of::<T>() { values.[f].fmt(out); }
    \\}
    \\fn forward<T: Struct>(values: T, out: &mut Output) where each T: Debug { print(&values, out); }
    \\fn bytes(s: &'static str) -> &'static [u8] { unsafe(ptr) { &*(s as *const str as *const [u8]) } }
    \\fn check(out: Output) -> i32 {
    \\    match (bytes(out.0), bytes(out.1), bytes(out.2)) {
    \\        ([b'3'], [b't', b'r', b'u', b'e'], [b'7']) => 1,
    \\        _ => 0
    \\    }
    \\}
;

test "rust.ext_comptime each field implements Debug" {
    const start = "let mut out = Output(\"\", \"\", \"\"); ";
    const finish = " check(out)";
    for ([_]Case{
        .{
            103,
            "fn score<T>(v: G<T>) -> i32 where for<K: Field<G<T>>> K::Type: Weigh { let mut n = 0; inline for f in fields_of(v) { n |= v.[f].weigh(); } n }",
            "score(G { x: true, y: 3 })",
        },
        .{
            0,
            "fn check<T>() where each T: Weigh {} fn pass<T>() where for<K: Field<G<T>>> K::Type: Weigh { check::<G<T>>(); }",
            "pass::<bool>(); 0",
        },
        .{ 0, "fn check<T>() where for<K: Field<T>> K::Type: Weigh {}", "check::<U>(); 0" },
        .{
            0,
            "trait Mark {} impl Mark for bool {} impl<T: Mark> Mark for G<T> {} impl Mark for i32 {} fn check<T>() where for<K: Field<T>> K::Type: Mark {}",
            "check::<G<G<bool>>>(); 0",
        },
        .{ 1, print_fields, start ++ "forward((3i32, true, 7u8), &mut out);" ++ finish },
        .{ 1, print_fields, start ++ "forward(((3i32, true), 7u8), &mut out);" ++ finish },
        .{
            1,
            print_fields,
            start ++ "forward(p(), &mut out); forward((), &mut out); forward((7u8,), &mut out);" ++ finish,
        },
        .{ 1, print_fields, start ++ "forward(Shown { a: 3 }, &mut out); forward((true, 7u8), &mut out);" ++ finish },
        .{
            103,
            "#[rustc_intrinsic] const fn wrapping_add<T>(x:T,y:T)->T; fn borrowed<T: Struct>(x: &T) -> i32 where each T: Weigh { let mut n = 0; inline for f in fields::<T>() { let item = &x.[f]; n = wrapping_add(n, item.weigh()); } n }",
            "borrowed(&p())",
        },
        .{
            103,
            "fn score<T: Struct>(v: T) -> i32 where each T: Weigh { let mut n = 0; inline for f in fields_of(v) { n |= v.[f].weigh(); } n }",
            "score(p())",
        },
        .{
            103,
            "fn score<T: Struct>(v: &T) -> i32 where each T: Weigh + Sized { let mut n = 0; inline for f in fields_of(v) { n |= v.[f].weigh(); } n }",
            "score(&p())",
        },
        .{
            3,
            "fn sized<V: Sized>(_: &V) -> i32 { 1 } fn count<T: Struct>(v: T) -> i32 { let mut n = 0; inline for f in fields_of(v) { n = n << 1 | sized(&v.[f]); } n }",
            "count((3i32, false))",
        },
        .{
            5,
            "#[rustc_intrinsic] fn size_of_val<T: MetaSized>(v: &T) -> usize; fn total<T: Struct>(v: T) -> i32 { let mut n = 0; inline for f in fields_of::<T>() { n |= size_of_val(&v.[f]) as i32; } n }",
            "total(p())",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s}\n  {?s}\n", .{ case[2], out.said.fault });
        try rust.compile.singleEdition(a, try source(a, case[1], case[2]), null, &out, .blaze);
        var code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
        defer code.deinit();
        try testing.expectEqual(case[0], (try code.getFn(*const fn () callconv(.c) i32, out.entry))());
    }
}

test "rust.ext_comptime field bounds reject the first failing field at the call" {
    for ([_]Refused{
        .{ "unsatisfied_bound", "fn check<T>() where for<K: Field<T>> K::Type: Weigh {}", "check::<Shape>(); 0", "" },
        .{
            "unsatisfied_bound",
            "struct Bad { pub first: G<Mute>, pub second: Mute } fn check<T>() where for<K: Field<T>> K::Type: Weigh {}",
            "check::<Bad>(); 0",
            "first",
        },
        .{
            "unsatisfied_bound",
            print_fields,
            "forward(M { loud: 3, mute: Mute(0) }, &mut Output(\"\", \"\", \"\")); 0",
            "mute",
        },
        .{ "unsatisfied_bound", print_fields, "print(&(3i32, Mute(0)), &mut Output(\"\", \"\", \"\")); 0", "1" },
        .{ "unsatisfied_bound", print_fields, "forward(Hidden { a: 3 }, &mut Output(\"\", \"\", \"\")); 0", "" },
        .{
            "unsatisfied_bound",
            print_fields ++ "fn missing<T: Struct>(v: &T, out: &mut Output) { print(v, out); }",
            "missing(&p(), &mut Output(\"\", \"\", \"\")); 0",
            "",
        },
        .{
            "unsatisfied_bound",
            "fn need<T: Weigh>(_: &T) {} fn missing<T: Struct>(v: &T) { inline for f in fields_of::<T>() { need(&v.[f]); } }",
            "missing(&p()); 0",
            "",
        },
        .{
            "unsatisfied_bound",
            "fn need<T: Weigh>(_: &T) {} fn wrong<T: Struct, U: Struct>(_: T, v: U) where each T: Weigh { inline for f in fields_of(v) { need(&v.[f]); } }",
            "wrong(p(), p()); 0",
            "",
        },
        .{
            "unsatisfied_bound",
            "fn need<T: Weigh>(_: &T) {} fn wrong<T: Struct>(v: T) where each T: Weigh { need(&v); }",
            "wrong((3i32, true)); 0",
            "",
        },
        .{ "gap", "fn invalid<T>() where for<F: Weigh> F: Weigh {}", "invalid::<P>(); 0", "" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const got = if (rust.compile.singleEdition(a, try source(a, case[1], case[2]), null, &out, .blaze)) |_|
            "accepted"
        else |err|
            out.said.fault orelse @errorName(err);
        errdefer debug.print("{s}\n  {s} {s}\n", .{ case[2], got, out.said.member });
        try testing.expectEqualStrings(case[0], got[0 .. mem.indexOfScalar(u8, got, ' ') orelse got.len]);
        try testing.expectEqualStrings(case[3], out.said.member);
        if (case[3].len != 0) try testing.expect(mem.indexOf(u8, got, "Mute") != null);
    }
}

// The source of the values and the record are in a package that the loop's own package does not know, so only the
// instance can find their impls. `S::Error` of a source with a lifetime makes the loans of the copies ask for them.
const reader =
    \\#[lang="panic_const_add_overflow"] fn over() -> ! { loop {} }
    \\pub enum Stop<E> { No, At(E) }
    \\pub trait Source { type Error; fn word(&mut self, out: &mut i32) -> Stop<Self::Error>; }
    \\pub trait Take { fn fill<S: Source>(&mut self, from: &mut S) -> Stop<S::Error>; }
    \\impl Take for i32 { fn fill<S: Source>(&mut self, from: &mut S) -> Stop<S::Error> { from.word(self) } }
    \\pub struct Small(pub i32);
    \\impl Take for Small { fn fill<S: Source>(&mut self, from: &mut S) -> Stop<S::Error> { from.word(&mut self.0) } }
    \\pub fn next(n: &mut i32, out: &mut i32) { *n += 1; *out = *n; }
    \\pub fn fill<T: Struct, S: Source>(value: &mut T, from: &mut S) -> Stop<S::Error> where each T: Take {
    \\    inline for f in fields::<T>() {
    \\        match value.[f].fill(from) { Stop::No => {}, Stop::At(e) => return Stop::At(e) }
    \\    }
    \\    Stop::No
    \\}
;

/// A record of `count` fields, an even number, and a `main` that fills it from a source with a lifetime and adds the
/// first and the last. Field `odd` has the type `Quiet`.
fn filled(a: mem.Allocator, count: usize, odd: ?usize) ![]const u8 {
    var types: []const u8 = "";
    var values: []const u8 = "";
    for (0..count) |i| {
        const ty: [2][]const u8 = if (odd == i)
            .{ "Quiet", "Quiet" }
        else if (i % 2 == 0)
            .{ "i32", "0" }
        else
            .{ "dep::Small", "dep::Small(0)" };
        types = try std.fmt.allocPrint(a, "{s}pub f{d}: {s}, ", .{ types, i, ty[0] });
        values = try std.fmt.allocPrint(a, "{s}f{d}: {s}, ", .{ values, i, ty[1] });
    }
    return mem.concat(a, u8, &.{
        "#![feature(no_core)] #![no_core] #![no_main]\nextern crate dep;\npub struct Quiet;\n",
        "struct Counter<'n> { n: &'n mut i32 }\n",
        "impl dep::Source for Counter<'_> { type Error = i32; fn word(&mut self, out: &mut i32) -> dep::Stop<i32> { dep::next(self.n, out); dep::Stop::No } }\n",
        "pub struct Row { ",
        types,
        "}\n",
        entry,
        "{\n    let mut n = 0;\n    let mut row = Row { ",
        values,
        "};\n    match dep::fill(&mut row, &mut Counter { n: &mut n }) { dep::Stop::No => row.f0 + row.",
        try std.fmt.allocPrint(a, "f{d}", .{count - 1}),
        ".0, dep::Stop::At(e) => e }\n}",
    });
}

test "rust.ext_comptime a loop over fields uses the impls of a later package" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    // Without the impls the proof of two fields fails, and that of 40 takes too long to wait for. So two come first.
    for ([_]usize{ 2, 40 }) |count| {
        try @import("programs.zig").expectAcross(
            header ++ reader,
            try filled(arena.allocator(), count, null),
            .{ .blaze, .blaze },
            @intCast(1 + count),
        );
    }
}

test "rust.ext_comptime a field of a later package without the impl is refused by name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    var s = try @import("../session.zig").Session.init(a, &.{});
    const dep = try rust.compile.add(&s, header ++ reader, &out, .blaze, &.{});
    const caller = try filled(a, 40, 17);
    const got = if (rust.compile.onTop(a, &s, caller, null, &out, .blaze, &.{.{ .name = "dep", .crate = dep }})) |_|
        "accepted"
    else |err|
        out.said.fault orelse @errorName(err);
    errdefer debug.print("{s}\n  {s} '{s}'\n", .{ caller, got, out.said.member });
    try testing.expectStringStartsWith(got, "unsatisfied_bound");
    try testing.expect(mem.indexOf(u8, got, "Quiet") != null);
    try testing.expectEqualStrings("f17", out.said.member);
}

test "rust.ext_comptime two fields emit the same instructions as two calls" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const main =
        \\#[unsafe(no_mangle)] pub extern "C" fn main(x: i32, _: *const u8) -> i32 {
        \\    score(&(x, x == 0))
        \\}
    ;
    var words: [2][]const u32 = undefined;
    for ([_][]const u8{
        "fn score(v: &(i32, bool)) -> i32 { let mut n = 0; n |= v.0.weigh(); n |= v.1.weigh(); n }",
        "fn score<T: Struct>(v: &T) -> i32 where each T: Weigh { let mut n = 0; inline for f in fields::<T>() { n |= v.[f].weigh(); } n }",
    }, &words) |items, *result| {
        var out: mono.Product = .{};
        errdefer debug.print("{s}\n  {?s}\n", .{ items, out.said.fault });
        try rust.compile.singleEdition(a, try mem.concat(a, u8, &.{ header, items, main }), null, &out, .blaze);
        const image = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        result.* = image.words.items[0..image.code_words];
    }
    try testing.expectEqualSlices(u32, words[0], words[1]);
}

test "rust.ext_comptime loops over fields run natively" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    var failed: u32 = 0;
    for (accepted) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        rust.compile.single(a, try source(a, case[1], case[2]), null, &out) catch |err| {
            failed += 1;
            debug.print("{s}\n  {s} {?s}\n", .{ case[2], @errorName(err), out.said.fault });
            if (failed == 1) if (@errorReturnTrace()) |t| debug.dumpErrorReturnTrace(t);
            continue;
        };
        const code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
        const got = (try code.getFn(*const fn () callconv(.c) i32, out.entry))();
        if (got == case[0]) continue;
        failed += 1;
        debug.print("{s}\n  expected {d}, got {d}\n", .{ case[2], case[0], got });
    }
    try testing.expectEqual(0, failed);
}

test "rust.ext_comptime refuses by name and names the field" {
    var failed: u32 = 0;
    for (refused) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const got = if (rust.compile.single(a, try source(a, case[1], case[2]), null, &out)) |_|
            "accepted"
        else |err|
            out.said.fault orelse @errorName(err);
        // A type can follow the code.
        const code = got[0 .. mem.indexOfScalar(u8, got, ' ') orelse got.len];
        if (mem.eql(u8, code, case[0]) and mem.eql(u8, out.said.member, case[3])) continue;
        failed += 1;
        debug.print("{s}\n  expected {s} '{s}', got {s} '{s}'\n", .{ case[2], case[0], case[3], got, out.said.member });
    }
    try testing.expectEqual(0, failed);
}

// Checks the generic function itself: no instance of it exists.
test "rust.ext_comptime a borrow of a member holds the whole value" {
    const help =
        \\ fn keep<V>(v: &V) -> &i32 { loop {} } fn look<V>(v: &V) {} fn change<V>(v: &mut V) {} fn take<V>(v: V) {}
        \\
    ;
    var rows: @import("programs.zig").Rows = .{};
    for ([_]struct { bool, []const u8 }{
        .{ true, "fn f<T: Struct>(x: &T) { inline for m in fields::<T>() { let item = &x.[m]; look(item); } }" },
        // No bound says yet that a member lives as long as the value, so the loop is refused although nothing is wrong.
        .{
            false,
            "fn f<'a, T: Struct>(x: &'a T, y: &'a i32) -> &'a i32 { let mut held = y; inline for m in fields::<T>() { held = keep(&x.[m]); } held }",
        },
        .{ true, "fn f<T: Struct>(mut x: T) { inline for m in fields::<T>() { look(&x.[m]); change(&mut x); } }" },
        // It outlives the value.
        .{
            false,
            "fn f<'a, T: Struct>(x: T, y: &'a i32) -> &'a i32 { let mut held = y; inline for m in fields::<T>() { held = keep(&x.[m]); } held }",
        },
        .{
            false,
            "fn f<'a, 'b, T: Struct>(x: &'b T, y: &'a i32) -> &'a i32 { let mut held = y; inline for m in fields::<T>() { held = keep(&x.[m]); } held }",
        },
        .{
            false,
            "fn f<T: Struct>(x: T, y: &i32) { let mut held = y; inline for m in fields::<T>() { held = keep(&x.[m]); } take(x); look(held); }",
        },
        // The value changes while it is held.
        .{
            false,
            "fn f<T: Struct>(mut x: T) { inline for m in fields::<T>() { let item = &x.[m]; change(&mut x); look(item); } }",
        },
        .{
            false,
            "fn f<T: Struct>(mut x: T, y: &i32) { let mut held = y; inline for m in fields::<T>() { look(held); held = keep(&x.[m]); change(&mut x); } }",
        },
        // A member is not moved out of a borrow, or used after the value went.
        .{ false, "fn f<T: Struct>(x: &T) { inline for m in fields::<T>() { take(x.[m]); } }" },
        .{ false, "fn f<T: Struct>(x: T) { take(x); inline for m in fields::<T>() { look(&x.[m]); } }" },
        // The payload of the active variant follows the same rules.
        .{
            true,
            "fn f<E: Enum>(x: &E) { inline for arm in x { let p = arm.payload; inline for m in p { look(m); } } }",
        },
        .{
            false,
            "fn f<'a, E: Enum>(x: &'a E, y: &'a i32) -> &'a i32 { let mut held = y; inline for arm in x { let p = arm.payload; inline for m in p { held = keep(m); } } held }",
        },
        .{
            false,
            "fn f<'a, 'b, E: Enum>(x: &'b E, y: &'a i32) -> &'a i32 { let mut held = y; inline for arm in x { let p = arm.payload; inline for m in p { held = keep(m); } } held }",
        },
        .{
            false,
            "fn f<'a, 'b, E: Enum>(x: &'b E, y: &'a i32) -> &'a i32 { let mut held = y; inline for arm in x { let p = arm.payload; inline for m in p { held = keep(m.value); } } held }",
        },
        .{
            false,
            "fn f<E: Enum>(mut x: E) { inline for arm in &x { let p = arm.payload; inline for m in p { change(&mut x); look(m); } } }",
        },
        .{
            false,
            "fn f<E: Enum>(mut x: E, y: &i32) { let mut held = y; inline for arm in &x { let p = arm.payload; inline for m in p { held = keep(m); } } change(&mut x); look(held); }",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const at = comptime mem.findScalarLast(u8, header[0..mem.find(u8, header, "#[lang").?], ']').? + 1;
        const text = try mem.concat(arena.allocator(), u8, &.{ header[0..at], case[1], help, header[at..] });
        const got = @import("solve.zig").acceptsIn(.blaze, text);
        if (got) |yes| {
            if (yes != case[0]) {
                rows.wrong(case[1], if (case[0]) "accepted" else "refused", if (yes) "accepted" else "refused", "");
            }
        } else |err| rows.wrong(case[1], if (case[0]) "accepted" else "refused", @errorName(err), "");
    }
    try rows.end();
}

test "rust.ext_comptime Rust 2024 inline domains need no imports" {
    const items =
        \\fn count<E: Enum, T: Struct>() -> i32 {
        \\    let mut n = 0;
        \\    inline for _ in variants::<E>() { n += 1; }
        \\    inline for v in variants::<E>() { if v.index == 0 { let _ = v.name; } }
        \\    inline for f in fields::<T>() { let _ = f.offset; }
        \\    n
        \\}
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    errdefer debug.print("fault {?s}\n", .{out.said.fault});
    try rust.compile.singleEdition(a, try source(a, items, "count::<Shape, P>()"), null, &out, .rust2024);
}

test "rust.ext_comptime generic variants expand per enum and return static names" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const items =
        \\pub enum Signal { Stop, Go(bool) }
        \\fn name<E: Enum>(index: usize) -> &'static str {
        \\    inline for v in variants::<E>() {
        \\        if v.index == index { return v.name; }
        \\    }
        \\    ""
        \\}
        \\fn count<E: Enum>() -> i32 {
        \\    let mut n = 0;
        \\    inline for _ in variants::<E>() { n += 1; }
        \\    n
        \\}
        \\fn bytes(s: &'static str) -> &'static [u8] { unsafe(ptr) { &*(s as *const str as *const [u8]) } }
    ;
    const main =
        \\match (bytes(name::<Shape>(1)), bytes(name::<Signal>(1))) {
        \\    ([b'L', b'i', b'n', b'e'], [b'G', b'o']) => if count::<Shape>() == 3 { count::<Signal>() } else { 0 },
        \\    _ => 0
        \\}
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    errdefer debug.print("fault {?s}\n", .{out.said.fault});
    try rust.compile.singleEdition(a, try source(a, items, main), null, &out, .blaze);
    const code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
    try testing.expectEqual(2, (try code.getFn(*const fn () callconv(.c) i32, out.entry))());
}

test "rust.ext_comptime reflected constructors, tags and generic field layout" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const items =
        \\#[repr(C)] struct Pair { pub x: i32, pub y: bool }
        \\enum Mode { Off, #[blaze::tag("on")] HTTPServer }
        \\fn second<E: UnitEnum>() -> Maybe<E> {
        \\    inline for v in variants::<E>() {
        \\        if v.index == 1 { return Maybe::Yes(v.value); }
        \\    }
        \\    Maybe::No
        \\}
        \\fn bytes(s: &'static str) -> &'static [u8] { unsafe(ptr) { &*(s as *const str as *const [u8]) } }
        \\fn fields_sum<T: Struct>() -> usize {
        \\    let mut n = 0usize;
        \\    inline for f in fields::<T>() { n += f.size; n += f.align; n += f.offset; }
        \\    n
        \\}
    ;
    const main =
        \\if let Maybe::Yes(Mode::HTTPServer) = second::<Mode>() {
        \\    inline for v in variants::<Mode>() {
        \\        if let [b'o', b'n'] = bytes(v.tag) {
        \\            if let [b'h', b't', b't', b'p', b'_', b's', b'e', b'r', b'v', b'e', b'r'] = bytes(v.snake) {
        \\                return fields_sum::<Pair>() as i32;
        \\            }
        \\        }
        \\    }
        \\}
        \\0
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    errdefer debug.print("fault {?s}\n", .{out.said.fault});
    try rust.compile.singleEdition(a, try source(a, items, main), null, &out, .blaze);
    const code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
    try testing.expectEqual(14, (try code.getFn(*const fn () callconv(.c) i32, out.entry))());
}

test "rust.ext_comptime reflection refuses wrong domains and hidden members" {
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "not_iterable", "", "inline for _ in variants::<P>() {} 0" },
        .{ "not_iterable", "", "inline for _ in variants::<u32>() {} 0" },
        .{ "not_iterable", "", "inline for _ in fields::<Shape>() {} 0" },
        .{ "unsatisfied_bound", "", "inline for v in variants::<Shape>() { let _ = v.value; } 0" },
        .{ "no_field", "", "inline for v in variants::<Shape>() { let _ = v.offset; } 0" },
        .{ "not_iterable", "", "inline for _ in fields::<i32>() {} 0" },
        .{ "private", "", "inline for _ in fields::<Hidden>() {} 0" },
        .{ "private", "mod inner { enum Secret { A, B } }", "inline for _ in variants::<inner::Secret>() {} 0" },
        .{ "unsatisfied_bound", "fn unbound<E>() { inline for _ in variants::<E>() {} }", "unbound::<Shape>(); 0" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s}\n", .{case[2]});
        const got = if (rust.compile.singleEdition(a, try source(a, case[1], case[2]), null, &out, .blaze)) |_|
            "accepted"
        else |err|
            out.said.fault orelse @errorName(err);
        try testing.expectEqualStrings(case[0], got[0 .. mem.indexOfScalar(u8, got, ' ') orelse got.len]);
    }
}

test "rust.ext_comptime where const selects only true instances" {
    const pre = comptime blk: {
        @setEvalBranchQuota(1_000_000);
        break :blk "#![feature(blaze_comptime)]\n" ++
            mono.reduced[0..mem.indexOf(u8, mono.reduced, "pub const fn identity").?] ++
            \\struct Key<const B: bool>;
            \\trait Allowed {}
            \\const fn allowed<const B: bool>() -> bool { B }
            \\impl<const B: bool> Allowed for Key<B> where const { allowed::<B>() } {}
            \\fn require<T: Allowed>() -> i32 { 7 }
        ;
    };
    for ([_][]const u8{ "true", "false" }, 0..) |arg, i| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{ pre, entry, "{ require::<Key<", arg, ">>() }" });
        var out: mono.Product = .{};
        if (rust.compile.singleEdition(a, src, null, &out, .blaze)) |_| {
            try testing.expectEqual(0, i);
        } else |err| {
            if (i == 0) return err;
            try testing.expect(mem.startsWith(u8, out.said.fault orelse @errorName(err), "unsatisfied_bound"));
        }
    }
}

test "rust.contracts disabled checks still type check the conditions in parameter scope" {
    const pre = comptime blk: {
        @setEvalBranchQuota(1_000_000);
        break :blk mono.reduced[0..mem.indexOf(u8, mono.reduced, "pub const fn identity").?] ++
            \\#[rustc_builtin_macro(contracts_requires)] pub macro before($t:tt) {}
            \\#[rustc_builtin_macro(contracts_ensures)] pub macro after($t:tt) {}
        ;
    };
    const program =
        \\fn f(x: bool) -> bool { x }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { if f(true) { 7 } else { 0 } }
    ;
    for ([_][]const u8{
        "#[crate::before(false)] #[crate::after(move |r: &bool| if *r { false } else { x })]",
        "#[crate::before(42u8)]",
        "#[crate::after(|r: &u8| true)]",
        "#[crate::after(|r| 42u8)]",
    }, 0..) |attrs, i| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{ pre, attrs, program });
        var out: mono.Product = .{};
        if (rust.compile.singleEdition(a, src, null, &out, .blaze)) |_| {
            try testing.expectEqual(0, i);
            if (@import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64) {
                const code = try @import("../../codegen/tests/calling.zig").publish(a, &out.module);
                try testing.expectEqual(7, (try code.getFn(*const fn () callconv(.c) i32, out.entry))());
            }
        } else |err| {
            if (i == 0) return err;
            try testing.expect(mem.startsWith(u8, out.said.fault orelse @errorName(err), "mismatched_types"));
        }
    }
}

const descriptions =
    \\struct Id(u128);
    \\#[rustc_intrinsic] const fn type_id<T:PointeeSized>() -> Id;
    \\#[lang="blaze_type_desc"]
    \\enum TypeDesc { Existing(Id), Record(&'static [Column]), Error(&'static str) }
    \\struct Column { name: &'static str, ty: TypeDesc }
    \\impl TypeDesc {
    \\    const fn of<T>() -> Self { Self::Existing(type_id::<T>()) }
    \\}
    \\
;

test "rust.ext_comptime line descriptions give the same record as a written type in another crate" {
    const schema = header ++ descriptions ++
        \\const fn line(s: &'static [u8]) -> Column {
        \\    let (name, ty) = match s {
        \\        [n, b':', b' ', b'i', b'3', b'2'] => (*n, TypeDesc::of::<i32>()),
        \\        [n, b':', b' ', b'b', b'o', b'o', b'l'] => (*n, TypeDesc::of::<bool>()),
        \\        _ => (0u8, TypeDesc::Error("expected name: type")),
        \\    };
        \\    Column { name: match name { b'x' => "x", b'y' => "y", _ => "" }, ty }
        \\}
        \\const ROW: TypeDesc = TypeDesc::Record(&[line(b"y: bool"), line(b"x: i32")]);
        \\pub type Row = const { ROW };
        \\#[rustc_intrinsic] const fn wrapping_add<T>(x:T,y:T)->T;
        \\pub fn score(row: Row) -> i32 {
        \\    let mut total = 0;
        \\    inline for f in all(&row) { total = wrapping_add(total, row.[f].weigh()); }
        \\    total
        \\}
    ;
    const caller =
        \\#![feature(no_core)] #![no_core] #![no_main]
        \\extern crate dep;
        \\fn make() -> (x: i32, y: bool) { (y: true, x: 3) }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let row: dep::Row = make();
        \\    let (y:, x:) = row;
        \\    if y { dep::score((x:, y:)) } else { row.x }
        \\}
    ;
    try @import("programs.zig").expectAcross(schema, caller, .{ .blaze, .blaze }, 103);
}

test "rust.ext_comptime an existing type keeps its methods through a description" {
    const user =
        \\struct Point(i32);
        \\impl Point { fn read(self) -> i32 { self.0 } }
        \\fn make() -> const { TypeDesc::of::<Point>() } { Point(42) }
        \\fn f() -> i32 { make().read() }
    ;
    try @import("programs.zig").expectProgramIn(.blaze, header ++ descriptions, user, 42);
}

test "rust.ext_comptime a type description waits for the type argument of the alias" {
    const user =
        \\#[lang="blaze_described"] trait Described<const D: TypeDesc> { type Output; }
        \\type Selected<T> = const { TypeDesc::of::<T>() };
        \\fn take(x: Selected<i32>, yes: Selected<bool>) -> i32 { if yes { x } else { 0 } }
        \\fn f() -> i32 { take(37, true) }
    ;
    try @import("programs.zig").expectProgramIn(
        .blaze,
        "#![feature(adt_const_params,generic_const_exprs)]" ++ header ++ descriptions,
        user,
        37,
    );
}

test "rust.contracts native clauses see parameters and a borrowed result" {
    const solve = @import("solve.zig");
    try testing.expectEqual(null, try solve.checkIn(.blaze2027,
        \\#[blaze::requires(x)]
        \\#[blaze::ensures(|out| *out && x)]
        \\fn f(x: bool) -> bool { x }
    ));
    try testing.expectEqual(.mismatched_types, try solve.checkIn(.blaze2027,
        \\#[blaze::requires(x)]
        \\fn f(x: u8) -> u8 { x }
    ));
}
