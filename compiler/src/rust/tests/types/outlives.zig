const std = @import("std");

// `sound` bodies are valid Rust that only regions can prove.
const Case = struct { owed: usize, sound: bool = false, source: []const u8 };

fn expectOwed(decl: []const u8, cases: []const Case) !void {
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case.source});
        var buf: [4096]u8 = undefined;
        const text = try std.fmt.bufPrint(&buf, "{s}{s}", .{ case.source, decl });
        try std.testing.expectEqual(case.owed, try @import("../solve.zig").owes(text, !case.sound));
    }
}

test "rust.body a declared 'static matches erased types and is owed" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Sized; fn deref(&self)->&Self::Target;} trait Say{fn say(&self){}} trait Any{} impl Say for dyn Any+'static {} impl<T:Say> Say for Own<T>{} struct Own<T>(T); struct Ptr<T:?Sized>(*const T); impl<T:?Sized+Say> Say for Ptr<T>{} impl Say for &'static str{} trait From<T>{fn from(t:T)->Self;} impl From<&'static str> for u8{fn from(t:&'static str)->u8{1}} trait Get{type X;fn get(&self)->Self::X;} impl Get for u8{type X=&'static str; fn get(&self)->&'static str{\"a\"}} fn say<T:Say>(_:T){} fn take(_:&str){} fn need<T:Get<X=&'static str>>(_:T){} trait Tab{type Y:From<&'static str>;} impl dyn Any{fn is(&self)->bool{true}} trait Put<'a>{fn put(&self,x:&'a u8);} impl Put<'static> for bool{fn put(&self,x:&'static u8){}}";
    try expectOwed(decl, &.{
        .{ .owed = 1, .sound = true, .source = "fn f(p:Ptr<dyn Any>){say(p)}" },
        .{ .owed = 1, .sound = true, .source = "fn f(){say(\"a\")}" },
        .{ .owed = 1, .source = "fn f(x:&str){say(x)}" },
        .{ .owed = 1, .source = "fn f(x:&str){say(Own(x))}" },
        .{ .owed = 1, .sound = true, .source = "fn f(){let x:u8=From::from(\"a\");}" },
        .{ .owed = 1, .source = "fn f(a:&str){let x=<u8 as From<_>>::from(a);}" },
        .{ .owed = 0, .source = "fn f(x:u8){let mut a=\"b\"; a=x.get(); let z=[a,x.get()]; take(z[0])}" },
        .{ .owed = 0, .source = "fn f(x:u8){need(x)}" },
        .{ .owed = 0, .source = "fn f<T:From<&'static str>>()->T{T::from(\"a\")}" },
        .{ .owed = 0, .source = "fn f<T:Tab>()->T::Y{<T::Y as From<_>>::from(\"a\")}" },
        .{ .owed = 1, .source = "fn f(x:&dyn Any)->bool{x.is()}" },
        .{ .owed = 1, .source = "fn f(t:bool,x:u8){t.put(&x)}" },
        .{
            .owed = 1,
            .source = "fn f(x:&u8){Own(1u8).put(x)} trait P<'a>{fn put(&self,x:&'a u8);} impl P<'static> for Own<u8>{fn put(&self,x:&'static u8){}}",
        },
    });
}

test "rust.body outlives obligations are proved from types or handed to flow" {
    const decl =
        " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"fn_once\"] trait Once<A>{#[lang=\"fn_once_output\"] type Output;} fn want<T:'static>(_:T){} trait Any{} impl<T:'static> Any for T{} fn any<T:Any>(_:T){} struct Own<T>(T); trait Long:'static{} trait Longer:Long{} struct Held<'a,T:'a>(&'a T); trait Show{} impl<'a,T:'a> Show for Held<'a,T>{} fn show<T:Show>(_:T){} fn near<'a,T:'a>(_:&'a T){} fn far<'a,T:'a>(_:T,_:&'a u8){} struct Cell<T>(*mut T); fn none<T>()->Cell<T>{loop{}} fn get<T>(_:&Cell<T>)->T{loop{}} fn put<T>(_:&Cell<T>,_:T){} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type T; fn deref(&self)->&Self::T;} struct Ptr<T>(T); struct In{a:u8} impl In{fn n(&self)->u8{0}} impl<T:'static> D for Ptr<T>{type T=In; fn deref(&self)->&In{loop{}}}";
    try expectOwed(decl, &.{
        // `T: 'static` through a call, directly and through an impl's condition.
        .{ .owed = 1, .source = "fn f(x:&u8){want(x)}" },
        .{ .owed = 1, .source = "fn f<T>(x:T){want(x)}" },
        .{ .owed = 1, .source = "fn f(x:&u8){any(x)}" },
        .{ .owed = 1, .source = "fn f(x:&u8){any(Own(x))}" },
        // The second proof must not find the first one's debt paid by a cache.
        .{ .owed = 2, .source = "fn f(x:&u8){any(x); any(x)}" },
        .{ .owed = 0, .source = "fn f(x:u8){want(x); any(Own(x))}" },
        .{ .owed = 0, .source = "fn f<T:'static>(x:T){want(Own(x))}" },
        .{ .owed = 0, .source = "fn f<T:Longer>(x:T){want(x)}" },
        // Each type around another asks for the one inside several times, and its debt is one all the same.
        .{
            .owed = 1,
            .source = "fn f<'a>(x:&'a u8){deep::<&'a u8>()} trait Tr{type O;type E;} struct Leaf<T>(T); impl<T:'static> Tr for Leaf<T>{type O=T;type E=u8;} struct Or<A,B>(A,B); impl<A:Tr,B:Tr<O=A::O,E=A::E>> Tr for Or<A,B>{type O=A::O;type E=A::E;} struct By<A>(A); trait Fit{} impl Fit for u8{} impl<A:Tr> Tr for By<A> where A::E:Fit{type O=A::O;type E=A::E;} type Two<A>=By<Or<By<A>,A>>; fn deep<T>() where Two<Two<Two<Two<Two<Two<Leaf<T>>>>>>>:Tr{}",
        },
        .{
            .owed = 0,
            .source = "fn f(x:u8){deep::<u8>()} trait Tr{type O;type E;} struct Leaf<T>(T); impl<T:'static> Tr for Leaf<T>{type O=T;type E=u8;} struct Or<A,B>(A,B); impl<A:Tr,B:Tr<O=A::O,E=A::E>> Tr for Or<A,B>{type O=A::O;type E=A::E;} struct By<A>(A); trait Fit{} impl Fit for u8{} impl<A:Tr> Tr for By<A> where A::E:Fit{type O=A::O;type E=A::E;} type Two<A>=By<Or<By<A>,A>>; fn deep<T>() where Two<Two<Two<Two<Two<Two<Leaf<T>>>>>>>:Tr{}",
        },
        // A goal that waits for its type owes once, at its own place.
        .{ .owed = 1, .source = "fn f(x:&u8){let o=none(); any(get(&o)); put(&o,x)}" },
        // An equal one at another place shares that proof, and owes itself as a goal.
        .{ .owed = 1, .source = "fn f(x:&u8){let o=none(); any(get(&o)); any(get(&o)); put(&o,x)}" },
        .{ .owed = 0, .source = "fn f(x:u8){let o=none(); any(get(&o)); put(&o,x)}" },
        // So does a dereference on the way to a member.
        .{ .owed = 1, .source = "fn f(x:Ptr<&u8>)->u8{x.a}" },
        .{ .owed = 1, .source = "fn f(x:Ptr<&u8>)->u8{x.n()}" },
        .{ .owed = 0, .source = "fn f(x:Ptr<u8>)->u8{x.n()}" },
        // A closure owes for what it captures.
        .{ .owed = 1, .source = "fn f(x:u8){let r=&x; want(move||{r;})}" },
        .{ .owed = 0, .source = "fn f(x:u8){want(move||{x;})}" },
        // A struct's own bound, and one that its header or a reference implies.
        .{
            .owed = 1,
            .sound = true,
            .source = "fn f<'a,T>(x:&'a T)->Bound<'a,T>{Bound(x)} struct Bound<'a,T:'a>(&'a T);",
        },
        // The trait's own `'static` wins over the reference's lifetime.
        .{ .owed = 0, .source = "fn f<'a>(x:&'a dyn Fixed)->&'a (dyn Fixed+'static){x} trait Fixed:'static{}" },
        .{ .owed = 0, .source = "fn f<T:Show>(x:T){show(x)}" },
        .{ .owed = 0, .source = "fn f<'a,T>(x:Held<'a,T>){show(x)}" },
        .{ .owed = 0, .source = "fn f<T>(x:&T){near(x)}" },
        .{ .owed = 1, .sound = true, .source = "fn f<T>(x:T,y:&u8){far(x,y)}" },
        .{
            .owed = 1,
            .source = "fn f<'a>(x:&'a u8)->impl Show+'static{Mine(x)} struct Mine<'a>(&'a u8); impl<'a> Show for Mine<'a>{}",
        },
        .{
            .owed = 1,
            .source = "fn f<'a>(x:&'a u8)->Own<impl Show+'static>{Own(Mine(x))} struct Mine<'a>(&'a u8); impl<'a> Show for Mine<'a>{}",
        },
    });
}

// rustc says the same of each. The two goals are equal but for a lifetime, and open until the last call.
test "rust.body a goal that shares a proof still owes its own lifetimes" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} impl Copy for u8{} impl<T> Copy for &T{} trait Kind{} impl Kind for u8{} impl Kind for u16{} trait Any{} impl Any for u8{} impl<A:Kind,B:'static> Any for Duo<A,B>{} fn any<T:Any>(_:T){} struct Duo<A,B>(A,B); struct Cell<T>(*mut T); fn none<T>()->Cell<T>{loop{}} fn get<T>(_:&Cell<T>)->T{loop{}} fn put<T>(_:&Cell<T>,_:T){}";
    inline for (.{
        .{
            true,
            "fn f(x:&'static u8,y:&'static u8){let o=none(); any(Duo(get(&o),x)); any(Duo(get(&o),y)); put(&o,1u8)}",
        },
        .{ false, "fn f(x:&'static u8,y:&u8){let o=none(); any(Duo(get(&o),x)); any(Duo(get(&o),y)); put(&o,1u8)}" },
        .{ false, "fn f(x:&u8,y:&'static u8){let o=none(); any(Duo(get(&o),x)); any(Duo(get(&o),y)); put(&o,1u8)}" },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[1]});
        try std.testing.expectEqual(row[0], try @import("../solve.zig").accepts(row[1] ++ decl));
        // `flow` proves a call's bounds itself, and refuses a debt that it did not come across.
        try std.testing.expectEqual(1, try @import("../solve.zig").goals(row[1] ++ decl));
    }
}
