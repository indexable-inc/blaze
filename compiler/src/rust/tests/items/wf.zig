const std = @import("std");
const items = @import("../solve.zig").items;

const lang =
    \\#![feature(no_core)] #![no_core]
    \\#[lang="pointee_sized"] trait PointeeSized{} #[lang="meta_sized"] trait MetaSized:PointeeSized{}
    \\#[lang="sized"] trait Sized:MetaSized{} #[lang="sync"] auto trait Sync{} impl<T:?Sized> !Sync for *const T{}
    \\trait A{} impl A for u8{} trait B{type X;} impl B for u8{type X=u16;}
;

fn table(cases: []const struct { []const u8, ?[]const u8 }) !void {
    for (cases) |case| {
        const got = items(try std.mem.concat(std.heap.page_allocator, u8, &.{ lang, case[0] })) catch |err| {
            std.debug.print("{s}\n", .{case[0]});
            return err;
        };
        errdefer std.debug.print("{s}: {s}\n", .{ case[0], got orelse "accepted" });
        try std.testing.expectEqual(case[1] == null, got == null);
        if (case[1]) |code| try std.testing.expectEqualStrings(code, got.?);
    }
}

test "rust.items a type that holds itself by value has no size" {
    try table(&.{
        .{ "struct S{x:S}", "E0072" },
        .{ "struct S(*const S,&'static S,[&'static S;2]);", null },
        .{ "struct P{q:Q} struct Q{p:P}", "E0072" },
        .{ "enum E{N,C(u8,(u8,E))}", "E0072" },
        .{ "struct S([S;2]);", "E0072" },
        .{ "enum O<T>{N,S(T)} struct S{x:O<S>}", "E0072" },
        .{ "struct R<T>(*const T); struct S{x:R<S>}", null },
        .{ "struct I<T>(u8,T); struct O<T>(I<T>); union U{x:u8} struct S{x:O<S>}", "E0072" },
        .{ "struct W<T>(T); struct S<T>(W<T>); struct Z(S<u8>);", null },
    });
}

test "rust.items a named type meets the bounds of what it names" {
    try table(&.{
        // Fields, signatures, constants and headers.
        .{ "struct S<T:A>(T); struct Z(S<u8>);", null },
        .{ "struct S<T:A>(T); struct Z(S<u16>);", "E0277" },
        .{ "struct S<T:A>(T); struct Z<T>(S<T>);", "E0277" },
        .{ "struct S<T:A>(T); struct Z<T:A>(S<T>);", null },
        .{ "struct S<T:A>(T); fn f(x:&S<u16>){}", "E0277" },
        .{ "struct S<T:A>(T); fn f()->*const S<u16>{loop{}}", "E0277" },
        .{ "struct S<T:A>(T); trait Q{} impl Q for S<u16>{}", "E0277" },
        .{ "struct S<T:A>(T); trait Q<T>{} impl Q<S<u16>> for u8{}", "E0277" },
        .{ "struct S<T:A>(T); fn f<T>() where S<T>:B{}", "E0277" },
        .{ "struct S(<u8 as B>::X);", null },
        .{ "struct S(<u16 as B>::X);", "E0277" },
        .{ "struct S<T>(T) where T:B<X=u8>; struct Z(S<u8>);", "E0271" },
        .{ "struct S<T>(T) where T:B<X=u16>; struct Z(S<u8>);", null },
        .{ "trait Q<T:A>{} fn f<T>()->impl Q<T>{loop{}}", "E0277" },
        .{ "trait Q<T:A>{} fn f<T:A>()->impl Q<T>{loop{}}", null },
        .{ "struct C(u8); trait D:Sync{} struct H{f:&'static dyn D} static X:H=0;", null },
        .{ "trait D<'a>:Sync{} struct H{f:&'static dyn for<'a> D<'a>} static X:H=0;", null },
        .{ "trait D<'a>{} struct H{f:&'static dyn for<'a> D<'a>} static X:H=0;", "E0277" },
        .{ "trait I{type T;} trait P{type T;type J:I<T=Self::T>;} struct W<X,Y>(X,Y); impl<X:I,Y:I<T=X::T>> I for W<X,Y>{type T=X::T;} struct V<X,Y>(X,Y); impl<X:P,Y:P<T=X::T>> P for V<X,Y>{type T=X::T;type J=W<X::J,Y::J>;}", null },
        .{ "trait I{type T;} fn f<L,R>() where for<'a> &'a L:I, for<'a> &'a R:I<T=<&'a L as I>::T>{}", null },
        // Sizes.
        .{ "struct S{x:[u8],y:u8}", "E0277" },
        .{ "struct S{y:u8,x:[u8]}", null },
        .{ "#[repr(packed)] struct S<T:?Sized>{x:T}", "E0277" },
        .{ "#[repr(packed)] struct S{x:[u8]}", null },
        .{ "enum E{C([u8])}", "E0277" },
        .{ "struct S<T:?Sized>{x:T,y:u8}", "E0277" },
        .{ "struct S(&'static [[u8]]);", "E0277" },
        .{ "fn f(x:[u8]){}", "E0277" },
        .{ "trait Q{fn f(x:[u8]);}", null },
        .{ "fn f<T:?Sized>()->T{loop{}}", "E0277" },
        .{ "static X:*const u8=0 as *const u8;", "E0277" },
        .{ "static mut X:*const u8=0 as *const u8;", null },
        .{ "trait P{type X;} impl<T> P for *mut T{type X=u8;} struct C<T:?Sized>(T); struct S(C<<*mut S as P>::X>); static X:S=0;", null },
        // What a trait asks of its impls.
        .{ "trait Q:A{} impl Q for u8{}", null },
        .{ "trait Q:A{} impl Q for u16{}", "E0277" },
        .{ "trait Q:A{} impl<T> Q for T{}", "E0277" },
        .{ "trait Q:A{} impl<T:A> Q for T{}", null },
        .{ "trait Q{type Y:A;} impl Q for u8{type Y=u8;}", null },
        .{ "trait Q{type Y:A;} impl Q for u8{type Y=u16;}", "E0277" },
        .{ "trait Q{type Y;} impl Q for u8{type Y=[u8];}", "E0277" },
        .{ "trait Q{type Y:B<X=u8>;} impl Q for u8{type Y=u8;}", "E0271" },
        .{ "trait Q{fn f(self);} impl<T> Q for T{fn f(self){}}", null },
        .{ "trait Q{fn f(self){}}", "E0277" },
        .{ "trait Q{fn f(self) where Self:Sized{}}", null },
    });
}

test "rust.items an impl's trait argument may be computed from its own self type" {
    try table(&.{
        .{ "trait F<R=<Self as T>::R>{} trait T:F{type R;} struct N<T>(T); impl<U> T for N<U>{type R=u8;} impl<U> F for N<U>{}", null },
        .{ "trait F<R=<Self as T>::R>{} trait T:F{type R;} struct N<T>(T); impl<U> T for N<U>{type R=u8;} impl<U> F<u16> for N<U>{}", "E0277" },
    });
}

test "rust.items an associated type is looked up where its parameter or impl declares it" {
    try table(&.{
        // The parameters of an item inside a function have the numbers of the function's own.
        .{ "trait C{type X;} fn f<T:B>() where T::X:A{fn g<T:C>() where T::X:A{}}", null },
        .{ "trait C{type X;} fn f<T:B+C>() where T::X:A{}", "E0221" },
        .{ "trait C{} fn f<T:B>(){fn g<T:C>() where T::X:A{}}", "E0220" },
        // `Self` in an impl of a trait.
        .{ "trait C<R>{type X; fn f()->Self::X;} struct N<T>(T); impl<T:B> C<N<T>> for T{type X=u8; fn f()->Self::X{loop{}}}", null },
        .{ "trait C{fn f(x:&u8);} impl<T:B> C for T{fn f(x:&Self::X){}}", "E0220" },
    });
}

test "rust.items an object type names a trait that a vtable can stand for" {
    const more = "#[lang=\"unsize\"] trait Unsize<T:?Sized>{} #[lang=\"dispatch_from_dyn\"] trait Go<T>{} #[lang=\"send\"] unsafe auto trait Send{} #[lang=\"clone\"] trait Clone:Sized{fn clone(&self)->Self;} struct P<T:?Sized>(*const T); impl<T:?Sized+Unsize<U>,U:?Sized> Go<P<U>> for P<T>{} struct N<T:?Sized>(*const T); trait G<T:?Sized>{} trait Bad{fn f();} trait E{} ";
    const cases = [_]struct { []const u8, bool }{
        // Every verdict is rustc's.
        .{ "trait D{fn f();} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f() where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f() where Self:Clone;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f<X>(&self,x:X);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<X>(&self,x:X) where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self,x:impl E);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<const K:usize>(&self);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f<'a>(&'a mut self,x:&'a u8)->&'a dyn D;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self)->Self;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self,x:&Self);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self,x:&dyn G<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self)->impl E;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self);} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(self:P<Self>);} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(self:N<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:P<P<Self>>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:&P<Self>);} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(self:&&Self);} fn u(_:&dyn D){}", false },
        .{ "trait D:Sized{} fn u(_:&dyn D){}", false },
        .{ "trait D where Self:Sized{} fn u(_:&dyn D){}", false },
        .{ "trait D:Clone{} fn u(_:&dyn D){}", false },
        .{ "trait D:Bad{} fn u(_:&dyn D){}", false },
        .{ "trait D:G<Self>{} fn u(_:&dyn D){}", false },
        .{ "trait C:G<Self>{} trait D:C{} fn u(_:&dyn D){}", false },
        .{ "trait D:G<u8>+Send{} fn u(_:&dyn D){}", true },
        .{ "trait D{const K:u8;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X<'a>;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X<'a> where Self:Sized;} fn u(_:&dyn D){}", true },
        .{ "trait D{type X;fn f(&self)->Self::X;} fn u(_:&dyn D<X=u8>){}", true },
        .{ "trait D:B<X=u8>{fn f(&self)->Self::X;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self)->Self::X where Self:B;} fn u(_:&dyn D){}", false },
        .{ "trait D{type X:G<Self>;} fn u(_:&dyn D<X=u8>){}", false },
        .{ "trait D{type X:G<Self::Y>;type Y;} fn u(_:&dyn D<X=u8,Y=u8>){}", true },
        .{ "trait D{fn f(&self) where Self:E;} fn u(_:&dyn D){}", false },
        .{ "trait D{fn f(&self) where Self:Send;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f<'a>(&'a self) where Self:'a;} fn u(_:&dyn D){}", true },
        .{ "trait D{fn f(&self) where u8:G<Self>;} fn u(_:&dyn D){}", false },
        // Where it is named.
        .{ "struct S(P<dyn Bad>);", false },
        .{ "type T=dyn Bad;", true },
        .{ "type T=dyn Bad; fn f(_:&T){}", false },
        .{ "impl E for dyn Bad{}", false },
        .{ "impl G<dyn Bad> for u8{}", false },
        .{ "impl dyn Bad{}", false },
        .{ "fn f(_:fn(&dyn Bad)){}", false },
        .{ "fn f<X:G<dyn Bad>>(){}", false },
        .{ "trait Q{type O:?Sized;} impl Q for u8{type O=dyn Bad;}", false },
        .{ "trait Q{fn m(&self,x:&dyn Bad);}", false },
        .{ "trait Q{fn f(&self,x:&dyn Q)->Self;}", false },
    };
    var wrong: usize = 0;
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const got = try items(try std.mem.concat(std.heap.page_allocator, u8, &.{ lang, more, case[0] }));
        if (std.mem.eql(u8, got orelse "", if (case[1]) "" else "E0038")) continue;
        std.debug.print("{s}: {s}\n", .{ case[0], got orelse "accepted" });
        wrong += 1;
    }
    try std.testing.expectEqual(0, wrong);
}
